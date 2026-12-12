"""End-to-end test of the Lean client against the Python s7commplus emulator.

Starts integration/emulator.py, runs lean-s7commplus-cli against it, and checks each
result against the emulator's data and against the Python client. The checks run
against whole replies, against replies split into 8-byte fragments, and in a V1
SessionKey session with split replies. In the SessionKey pass both clients get key2
instead of drawing it, so that the session key they derive from key2 and the emulator's
challenge is the one the emulator holds. Each builds a real blob from the other random
draws and legitimates with a password, but the emulator cannot decrypt a blob, checks
only its key ids and flags, and accepts any legitimation answer; the blob and the
answer are checked by the known-answer tests. The emulator reports a protection level
only through the test double in `sessionkey_emulator.py`, which drops it after any
answer; the last checks run the Lean client against its variants (no level, no drop,
full access).

usage: run.py
"""

import os
import subprocess
import sys
from pathlib import Path

from s7commplus import Client

sys.path.insert(0, str(Path(__file__).resolve().parent))
from sessionkey_emulator import KEY2, SESSION_KEY

ROOT = Path(__file__).resolve().parent.parent
CLI = ROOT / ".lake" / "build" / "bin" / ("lean-s7commplus-cli.exe" if os.name == "nt" else "lean-s7commplus-cli")


KEYED = False
PASSWORD = "secret"


def cli(port: int, *args: str, flags: tuple[str, ...] = ()) -> subprocess.CompletedProcess[str]:
    # --emulator: the emulator places keyed write replies' IntegrityIds differently from
    # a real controller of the same key family (LeanS7CommPlus.responseIntegrity), and its
    # EXPLORE reply has no ExploreId before the objects, plain or keyed.
    prefix = ["--emulator", "--test-key2", KEY2.hex(), "--password", PASSWORD] if KEYED else ["--emulator"]
    return subprocess.run(
        [str(CLI), *prefix, *flags, "127.0.0.1", str(port), *args], capture_output=True, text=True, timeout=60, check=False
    )


def patch_python_authenticator() -> None:
    """Give the Python client key2; it builds the blob and derives the session key."""
    from s7commplus.v1_session_key.real_plc import authenticator

    original = authenticator.RealPlcAuthenticator.__init__

    def with_key2(self: authenticator.RealPlcAuthenticator, key1: bytes | None = None, key2: bytes | None = None) -> None:
        original(self, key1, KEY2)

    authenticator.RealPlcAuthenticator.__init__ = with_key2  # type: ignore[method-assign]


def expect(condition: bool, message: str) -> None:
    if not condition:
        raise SystemExit(f"FAIL: {message}")
    print(f"ok: {message}")


def run_checks(max_response_pdu: int | None, sessionkey: bool = False) -> None:
    global KEYED
    KEYED = sessionkey
    arguments = ([] if max_response_pdu is None else [str(max_response_pdu)]) + (["--sessionkey"] if sessionkey else [])
    print(f"emulator max_response_pdu={max_response_pdu} sessionkey={sessionkey}")
    emulator = subprocess.Popen(
        [sys.executable, str(ROOT / "integration" / "emulator.py"), *arguments],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        text=True,
    )
    try:
        assert emulator.stdout is not None
        port = int(emulator.stdout.readline())

        read = cli(port, "read", "1", "2", "4")
        expect(read.returncode == 0 and read.stdout.strip() == "02030405", f"read DB1.2..6: {read.stdout!r} {read.stderr!r}")
        if sessionkey:
            expect(
                "legitimated, protection level 3 -> 1" in read.stderr,
                f"the legitimation is confirmed by the level read back: {read.stderr.strip()!r}",
            )
        whole = cli(port, "read", "1", "0", "16")
        expect(whole.stdout.strip() == bytes(range(16)).hex(), f"read DB1.0..16: {whole.stdout!r} {whole.stderr!r}")

        write = cli(port, "write", "1", "0", "aabb")
        expect(write.returncode == 0, f"write DB1.0..2: {write.stderr!r}")
        after = cli(port, "read", "1", "0", "4")
        expect(after.stdout.strip() == "aabb0203", f"read after write: {after.stdout!r}")

        # Several items per request: two per request forces three requests, and the
        # missing DB99 and the range past the end of DB1 fail on their own.
        multi_items = ["1:0:4", "7:0:4", "99:0:1", "1:12:4", "1:14:4"]
        multi = cli(port, "--max-items", "2", "read-multi", *multi_items)
        lines = multi.stdout.splitlines()
        expect(
            multi.returncode == 0 and lines[:2] == ["aabb0203", "00000000"] and lines[3] == "0c0d0e0f"
            and lines[2].startswith("error ") and lines[4].startswith("error ") and len(lines) == 5,
            f"read-multi over three requests: {multi.stdout!r} {multi.stderr!r}",
        )
        one = cli(port, "--max-items", "0", "--max-request-bytes", "0", "read-multi", *multi_items)
        expect(one.stdout == multi.stdout, f"read-multi in one request agrees: {one.stdout!r}")
        too_large = cli(port, "--max-request-bytes", "50", "read-multi", "1:0:4")
        expect(too_large.returncode != 0 and "alone needs" in too_large.stderr, f"an item too large is refused: {too_large.stderr.strip()!r}")
        written = cli(port, "--max-items", "1", "write-multi", "7:0:0102", "99:0:aa", "7:2:0304")
        expect(
            written.returncode == 0 and written.stdout.splitlines()[0] == "ok" and written.stdout.splitlines()[2] == "ok"
            and written.stdout.splitlines()[1].startswith("error "),
            f"write-multi over three requests: {written.stdout!r} {written.stderr!r}",
        )
        back = cli(port, "read", "7", "0", "4")
        expect(back.stdout.strip() == "01020304", f"read after write-multi: {back.stdout!r}")
        lids_written = cli(port, "--max-items", "1", "write-lids-multi", "0x8A0E0007:3:0:2=0a0b", "0x8A0E0001:10=00")
        lid_written = lids_written.stdout.splitlines()
        expect(
            lids_written.returncode == 0 and len(lid_written) == 2 and lid_written[0] == "ok" and lid_written[1].startswith("error "),
            f"write-lids-multi: {lids_written.stdout!r} {lids_written.stderr!r}",
        )
        lid_back = cli(port, "read", "7", "0", "4")
        expect(lid_back.stdout.strip() == "0a0b0304", f"read after write-lids-multi: {lid_back.stdout!r}")
        lids_multi = cli(port, "--max-items", "2", "read-lids-multi", "0x8A0E0001:3:0:4", "0x8A0E0001:10", "0x8A0E0007:3:0:4")
        lid_lines = lids_multi.stdout.splitlines()
        expect(
            lids_multi.returncode == 0 and len(lid_lines) == 3 and lid_lines[0] == "0x14 aabb0203"
            and lid_lines[1].startswith("error ") and lid_lines[2] == "0x14 0a0b0304",
            f"read-lids-multi: {lids_multi.stdout!r} {lids_multi.stderr!r}",
        )

        # read-lids: the emulator resolves only the ClassicBlob path [3, start, size] and
        # answers any other LID path with an item error.
        lids = cli(port, "read-lids", "0x8A0E0001", "3", "0", "4")
        expect(lids.returncode == 0 and lids.stdout.strip() == "0x14 aabb0203", f"read-lids DB1 [3, 0, 4]: {lids.stdout!r} {lids.stderr!r}")
        member = cli(port, "read-lids", "0x8A0E0001", "10")
        expect(member.returncode != 0 and "PLC error" in member.stderr, f"read-lids of a member path fails: {member.stderr.strip()!r}")

        browse = cli(port, "browse")
        expect(browse.returncode == 0 and browse.stdout.split("\n")[:2] == ["1 DB1", "7 DB7"], f"browse: {browse.stdout!r}")

        if sessionkey:
            # Without --emulator the client expects a key-family-01 controller, whose reply
            # IntegrityId is the request's id plus the sequence number. The emulator sends
            # its own counter, so the first keyed read, the protection level before the
            # legitimation (read id 0 at sequence 2), is already refused.
            controller = subprocess.run(
                [str(CLI), "--test-key2", KEY2.hex(), "--password", PASSWORD, "127.0.0.1", str(port),
                 "read", "1", "0", "4"],
                capture_output=True, text=True, timeout=60, check=False,
            )
            expect(
                controller.returncode != 0 and "reply does not end with IntegrityId 2" in controller.stderr,
                f"a controller-profile session with the emulator refuses its reply IntegrityId: {controller.stderr.strip()!r}",
            )
            # The emulator answers the renewal's SecurityKey write with a generic error
            # frame; the Lean client refuses it, keeps the old key and closes.
            renewed = cli(port, "read", "1", "0", "4", flags=("--renew",))
            expect(
                renewed.returncode != 0 and "did not accept the renewed SessionKey" in renewed.stderr,
                f"renewal against the emulator is refused: {renewed.stderr.strip()!r}",
            )

        missing = cli(port, "read", "99", "0", "1")
        expect(missing.returncode != 0, f"read of a missing DB fails: {missing.stderr.strip()!r}")

        again = cli(port, "--max-items", "2", "read-multi", *multi_items)
        lean_multi = [line.split()[0] for line in again.stdout.splitlines()]
        # Differential: the Python client sees the same data the Lean client wrote.
        client = Client()
        client.connect("127.0.0.1", port=port, password=PASSWORD if sessionkey else None)
        if sessionkey:
            expect(client._connection._session_key == SESSION_KEY, "Python client runs a SessionKey session")
        try:
            expect(client.db_read(1, 0, 4).hex() == after.stdout.strip(), "Python client agrees on DB1.0..4")
            ranges = [tuple(int(part) for part in item.split(":")) for item in multi_items]
            python_multi = [value.hex() if value else "error" for value in client.db_read_multi(ranges)]
            client.db_write(7, 0, b"\x01\x02\x03\x04")
        finally:
            client.disconnect()
        mine = cli(port, "read", "7", "0", "4")
        expect(mine.stdout.strip() == "01020304", f"Lean client reads the Python client's write: {mine.stdout!r}")
        expect(python_multi == lean_multi, f"Python db_read_multi agrees with read-multi: {python_multi!r}")
    finally:
        if emulator.stdin is not None:
            emulator.stdin.close()
        emulator.wait(timeout=30)


def run_legitimation_checks() -> None:
    """The protection-level checks around a SessionKey legitimation, against emulator
    variants: no level reported (the stock 0.9.0 emulator), a level that does not drop after the
    answer, and a PLC that already grants full access."""
    global KEYED
    KEYED = True
    cases = [
        (["--level", "none"], 1, "does not report a protection level"),
        (["--no-drop"], 1, "protection level unchanged at 3"),
        (["--level", "1"], 0, "not legitimated: the PLC grants full access (protection level 1)"),
    ]
    for options, code, message in cases:
        print(f"emulator sessionkey {' '.join(options)}")
        emulator = subprocess.Popen(
            [sys.executable, str(ROOT / "integration" / "emulator.py"), "--sessionkey", *options],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            text=True,
        )
        try:
            assert emulator.stdout is not None
            port = int(emulator.stdout.readline())
            result = cli(port, "read", "1", "0", "4")
            expect(
                result.returncode == code and message in result.stderr,
                f"{' '.join(options)}: exit {result.returncode}, {result.stderr.strip()!r}",
            )
            if code == 0:
                expect(result.stdout.strip() == bytes(range(4)).hex(), f"{' '.join(options)}: the read works")
        finally:
            if emulator.stdin is not None:
                emulator.stdin.close()
            emulator.wait(timeout=30)


def main() -> None:
    run_checks(None)
    run_checks(8)
    patch_python_authenticator()
    run_checks(8, sessionkey=True)
    run_legitimation_checks()
    print("integration: all checks passed")


if __name__ == "__main__":
    main()
