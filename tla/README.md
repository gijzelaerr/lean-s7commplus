# TLA+ models

Lean proves properties of bytes and of single-threaded state machines. These models cover
what Lean cannot state well: several tasks sharing a connection, a key switch with
frames in flight, sessions that end and come back. TLC checks them in CI
(`.github/workflows/ci.yml`, job "TLA+ models").

| Model | What it covers | Properties |
| --- | --- | --- |
| [AsyncClient](AsyncClient.tla) | s7commplus's asyncio client: tasks sharing one connection behind the request lock, replies matched by sequence number, drops and timeouts, and the auto-reconnect of a read (the first task to see a drop rebuilds the session, the others retry on it) | `NoWrongReply`, `NoSendOnClosed`, `OneAtATime`, `RebuildExclusive`, `FailsOnlyOnDrop`; liveness `AllFinish` |
| [Renewal](Renewal.tla) | V1 SessionKey renewal with notifications in flight | `PlcAcceptsEveryRequest`, `ClientOpensEveryFrame`, `IdsNeverRepeat`, `KeysInStep` |
| [Resubscribe](Resubscribe.tla) | data subscriptions across reconnects: `clear()`, `pending_restore`, `resubscribe()` | `NoneForgotten`, `NoStrayRestore` |
| [SequenceWrap](SequenceWrap.tla) | the 16-bit sequence number and the reply IntegrityId across the wrap (moduli scaled down) | `CurrentNotStale`, `LateIsStale`, `ReplyIdMatches`, `CounterInStep` |
| [Lifecycle](Lifecycle.tla) | connect, legitimate, renew, reconnect and close, each step able to fail | `LegitimatedOnlyByAcceptance`, `RememberOnlyAccepted`, `ClosedIsPlain`; liveness `Settles` |

## Bugs found

- **Renewal**: s7commplus verified a queued notification a second time when it was taken from the
  queue, using the key of that moment. A notification that arrived during a renewal was sealed
  with the old key, and once the new key was installed the session closed with an integrity
  error. `RenewalBug.cfg` keeps the old behaviour (`ReverifyQueued = TRUE`) and TLC must still
  find it. Fixed in gijzelaerr/s7commplus-python#317.
- **Resubscribe**: `SubscriptionRegistry.clear()` replaced the subscriptions still waiting to be
  restored with the live ones. A subscription that `resubscribe()` could not restore was lost
  once the next session ended with other subscriptions live. `ResubscribeBug.cfg` keeps the old
  behaviour (`KeepPending = FALSE`). Fixed in gijzelaerr/s7commplus-python#317. The Lean
  `SubscriptionRegistry.Registry.clear` mirrors s7commplus and was fixed the same way.

## Assumptions

`SequenceWrap` assumes that the controller adds the sequence number as sent, after the
wrap (`PlcAddsWrapped`). With the opposite assumption TLC finds the reply id wrong from the
first request after the wrap. No capture shows a controller past 65,536 requests in one
session.

## Trace validation

A model checks a design, not code. [trace/resubscribe.py](trace/resubscribe.py) ties
`Resubscribe` to s7commplus's `SubscriptionRegistry`: it drives the registry the way the
client does (subscribe, delete, a lost session, reconnect, `resubscribe()` with the PLC
refusing some subscriptions, ids restarting with every session), records the registry's
state after every step and has TLC check that the sequence is a behaviour of the model with
its invariants holding (`TraceResubscribe`, generated per run). CI checks 40 random traces of
60 steps against the s7commplus pin the Lean jobs use.

It found two more s7commplus bugs, both from ids being per session, fixed in
gijzelaerr/s7commplus-python#318 and mirrored in `SubscriptionRegistry.Registry.unregister`
and `SubscriptionRegistry.Registry.markSpecRestored`: deleting a live subscription also
forgot one still waiting under the same id, and `resubscribe()` marked the first waiting
subscription with an id restored rather than the one it recreated.

The other models are not trace-validated: their events (task scheduling, frames in flight,
key switches) are not visible from the registry-like objects a driver can step.

## Running

```console
curl -sSLfO https://github.com/tlaplus/tlaplus/releases/download/v1.8.0/tla2tools.jar
python3 tla/check.py tla2tools.jar
python3 tla/trace/resubscribe.py tla2tools.jar 40 60   # needs the pinned s7commplus installed
```

`check.py` runs every configuration. A `*Bug.cfg` must fail on the invariant it names, which
shows that the model can still find the bug.
