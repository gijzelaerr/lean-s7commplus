"""Trace validation of the Resubscribe model against s7commplus's SubscriptionRegistry.

usage: python tla/trace/resubscribe.py TLA2TOOLS_JAR [RUNS] [STEPS] [SEED]

Each run drives the installed s7commplus `SubscriptionRegistry` the way `Client` does
(`create_subscription()` registers, `delete_subscription()` unregisters, a lost session
calls `clear()`, `resubscribe()` recreates `pending_restore` with new ids and calls
`mark_restored()`, and a subscription the PLC refuses stays pending), records the
registry's state after every step, and asks TLC whether that sequence of states is a
behaviour of `Resubscribe.tla` (`TraceResubscribe.tla`). Subscription ids restart with
every session, as a PLC's do. A run passes when TLC accepts the whole trace and the
model's invariants hold on it.
"""

import pathlib
import random
import shutil
import subprocess
import sys
import tempfile

from s7commplus.subscription import SubscriptionItem, SubscriptionRegistry

HERE = pathlib.Path(__file__).resolve().parent
MODEL = HERE.parent / "Resubscribe.tla"
NAMES = ("a", "b", "c")


def items_of(name: str) -> tuple[SubscriptionItem, ...]:
    return (SubscriptionItem(access_area=0x8A0E0001, lids=(NAMES.index(name) + 1,)),)


def name_of(items: tuple[SubscriptionItem, ...]) -> str:
    return NAMES[items[0].lids[0] - 1]


class Driver:
    def __init__(self, rng: random.Random) -> None:
        self.rng = rng
        self.registry = SubscriptionRegistry()
        self.wanted: set[str] = set()
        self.ids: dict[int, str] = {}  # id -> name, for this session
        self.next_id = 1
        self.connected = True
        self.drops = 0

    def new_id(self) -> int:
        new = self.next_id
        self.next_id += 1
        return new

    def register(self, name: str) -> None:
        new = self.new_id()
        self.registry.register(new, items_of(name), change_counter=0, credit_limit=10, credit_step=5, queue_size=4)
        self.ids[new] = name

    def state(self) -> dict[str, object]:
        live = {self.ids[sid] for sid in self.registry.subscription_ids}
        pending = {name_of(spec.items) for spec in self.registry.pending_restore}
        return {"wanted": set(self.wanted), "live": live, "pending": pending,
                "connected": self.connected, "drops": self.drops}

    def step(self) -> bool:
        """One random action Client could take; False when none was possible."""
        choices = []
        if self.connected:
            choices += [("subscribe", n) for n in NAMES if n not in self.wanted]
            choices += [("unsubscribe", sid) for sid in self.registry.subscription_ids]
            choices.append(("drop", None))
            if self.registry.pending_restore:
                choices.append(("resubscribe", None))
        else:
            choices.append(("reconnect", None))
        action, arg = self.rng.choice(choices)
        if action == "subscribe":
            self.wanted.add(arg)
            self.register(arg)
        elif action == "unsubscribe":
            self.wanted.discard(self.ids[arg])
            self.registry.unregister(arg)
        elif action == "drop":
            self.registry.clear()
            self.connected = False
            self.drops += 1
        elif action == "reconnect":
            self.connected = True
            self.ids = {}
            self.next_id = 1
        else:
            for spec in self.registry.pending_restore:
                if self.rng.random() < 0.3:
                    continue  # the PLC refused it: it stays pending
                self.register(name_of(spec.items))
                self.registry.mark_restored(spec)
        return True


def tla_set(names: set[str]) -> str:
    return "{" + ", ".join(f'"{n}"' for n in sorted(names)) + "}"


def tla_state(state: dict[str, object]) -> str:
    return (f"[wanted |-> {tla_set(state['wanted'])}, live |-> {tla_set(state['live'])}, "
            f"pending |-> {tla_set(state['pending'])}, connected |-> {'TRUE' if state['connected'] else 'FALSE'}, "
            f"drops |-> {state['drops']}]")


def trace_module(states: list[dict[str, object]]) -> str:
    trace = ",\n    ".join(tla_state(s) for s in states)
    return f"""---- MODULE TraceResubscribe ----
EXTENDS Resubscribe, Sequences
VARIABLE i
SubsT == {tla_set(set(NAMES))}
Trace == <<
    {trace}
>>
At(k) == wanted = Trace[k].wanted /\\ live = Trace[k].live /\\ pending = Trace[k].pending
    /\\ connected = Trace[k].connected /\\ drops = Trace[k].drops
TraceInit == i = 1 /\\ At(1) /\\ Init
TraceNext == i < Len(Trace) /\\ i' = i + 1 /\\ Next
    /\\ wanted' = Trace[i + 1].wanted /\\ live' = Trace[i + 1].live /\\ pending' = Trace[i + 1].pending
    /\\ connected' = Trace[i + 1].connected /\\ drops' = Trace[i + 1].drops
TraceSpec == TraceInit /\\ [][TraceNext]_<<vars, i>>
TraceAccepted == i = Len(Trace) \\/ ENABLED TraceNext
====
"""


def check(jar: str, states: list[dict[str, object]], work: pathlib.Path) -> tuple[bool, str]:
    (work / "TraceResubscribe.tla").write_text(trace_module(states))
    (work / "TraceResubscribe.cfg").write_text(
        "CONSTANTS\n    Subs <- SubsT\n"
        f"    MaxDrops = {max(1, states[-1]['drops'])}\n    KeepPending = TRUE\n"
        "INIT TraceInit\nNEXT TraceNext\nINVARIANTS TraceAccepted NoneForgotten NoStrayRestore\n"
    )
    result = subprocess.run(
        ["java", "-cp", jar, "tlc2.TLC", "-deadlock", "-cleanup", "-noGenerateSpecTE", "-metadir", str(work / "states"),
         "-config", "TraceResubscribe.cfg", "TraceResubscribe"],
        cwd=work, capture_output=True, text=True, check=False,
    )
    output = result.stdout + result.stderr
    return "Model checking completed. No error has been found." in output, output


def main() -> int:
    jar = sys.argv[1]
    runs = int(sys.argv[2]) if len(sys.argv) > 2 else 20
    steps = int(sys.argv[3]) if len(sys.argv) > 3 else 40
    rng = random.Random(int(sys.argv[4]) if len(sys.argv) > 4 else 1)
    failures = 0
    with tempfile.TemporaryDirectory() as tmp:
        work = pathlib.Path(tmp)
        shutil.copy(MODEL, work / MODEL.name)
        for run in range(runs):
            driver = Driver(rng)
            states = [driver.state()]
            for _ in range(steps):
                driver.step()
                states.append(driver.state())
            ok, output = check(jar, states, work)
            if not ok:
                failures += 1
                print(f"FAIL: run {run}: TLC rejected the trace of {len(states)} states")
                print(output[-3000:])
    print(f"{runs} traces of {steps} steps checked against Resubscribe.tla, {failures} rejected")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
