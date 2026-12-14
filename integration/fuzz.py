"""Differential fuzzer: the Lean decoders against the Python reference.

Mutates valid VLQ and PValue encodings, GetVarSubstreamed replies, ServerSessionVersions,
type-information vartype and varname lists and subscription notifications (byte changes,
truncation, extension), decodes each input with both, and counts the
outcomes. "accept-different" (both accept, but
the value or the bytes consumed differ) must be zero. "lean-rejects" is expected where
the Lean decoders are stricter on purpose: out-of-range VLQs, a continuation flag on
the last VLQ byte, truncated values, arrays and structs, list elements that cross their
block's end, names not followed by a zero byte, and notifications whose item list has no
terminating status 0x00.

usage: fuzz.py [SEED]
"""

import logging
import os
import random
import struct
import subprocess
import sys
from collections import Counter
from pathlib import Path

from s7commplus import vlq
from s7commplus.codec import decode_pvalue_to_bytes, encode_pvalue_typed
from s7commplus.connection import _parse_get_var_substreamed_response, _parse_protection_level_response
from s7commplus.legitimation import decide_legitimation_mode, extract_session_version_string
from s7commplus.protocol import DataType
from s7commplus.subscription import parse_subscription_notification
from s7commplus.typeinfo import parse_varname_list, parse_vartype_list

ROOT = Path(__file__).resolve().parent.parent
ORACLE = ROOT / ".lake" / "build" / "bin" / ("lean-s7commplus-decode.exe" if os.name == "nt" else "lean-s7commplus-decode")

PYTHON = {
    "u32": vlq.decode_uint32_vlq,
    "u64": vlq.decode_uint64_vlq,
    "i32": vlq.decode_int32_vlq,
    "i64": vlq.decode_int64_vlq,
    "pvalue": lambda data, offset: (lambda r: (r[0].hex(), r[1]))(decode_pvalue_to_bytes(data, offset)),
    "challenge": lambda data, offset: (_parse_get_var_substreamed_response(data).hex(), 0),
    "level": lambda data, offset: (_parse_protection_level_response(data), 0),
    "mode": lambda data, offset: (legitimation_mode(data), 0),
    "vartypes": lambda data, offset: (lambda r: (";".join(
        f"{e.lid}:{e.symbol_crc}:{e.softdatatype}:{e.attribute_flags}:{e.bitoffsetinfo_flags}" for e in r[0]), r[1]))(
        parse_vartype_list(data, offset)),
    "varnames": lambda data, offset: (lambda r: (",".join(name.encode().hex() for name in r[0]), r[1]))(
        parse_varname_list(data, offset)),
    "notification": lambda data, offset: notification(data),
}

# Vartype and varname lists of two s7-ground-truth types (Tests.lean, testTypeInfoLists).
GT_SCRATCH_VARTYPES = "00d40200008009000000b861d3e8018ac008000000000a000000b3d89e43018ac019000000000b0000004fceac7c058ac008020002000c0000002a9e9064078ac008040004000d000000141e3c2a088ac008080008000e00000035967396308ac0080c000c000f000000a8af7114038ac008140014001000000044d5edab139ac008140016001600000016000000110000006842608b3e9ac0080a000c002c0000002c000000120000008e9569f60b8ac00844004400130000005146b3ab018ac0084800480014000000890571f9078ac0084a004a000000"
GT_SCRATCH_VARNAMES = "006905466c6167300005466c6167310007436f756e7465720005546f74616c0005526174696f00075072656369736500064c657474657200054c6162656c0006574c6162656c00084475726174696f6e000c416c61726d54726967676572000a416c61726d56616c7565000000"
GT_TIME_VARTYPES = "00d0020000800900000047aa325e0b8ac000040000000a000000d76b0b360b8ac000080004000b000000f173cb9b0b8ac0000c0008000c0000007e3a1e720b8ac00010000c000d000000f0ee8c37098ac000440010000e000000602fb55f098ac000460012000f0000002cb0b52e098ac000480014001000000042e2fec30a8ac0001400160011000000d223c7ab0a8ac00018001a0012000000485fb3a90a8ac0001c001e0013000000560997c243cac00000000000200000002200000043000002181cd03da0bbcf3d28f3cf3d00000000005814000000c6c8aeaa43cac000000000002c0000002e00000043000002181cd03dd4f2cf3d54f3cf3d00000000150000008a57aedb43cac00000000000380000003a00000043000002181cd03d28f3cf3d2cf5cf3d000000000000"


def lean_varnames(line: str) -> str:
    """The Lean oracle prints names as raw bytes; s7commplus decodes them as UTF-8 with replacement."""
    parts = line.split(" ")
    if parts[0] != "ok" or len(parts) != 3 or not parts[1]:
        return line
    names = ",".join(bytes.fromhex(name).decode("utf-8", errors="replace").encode().hex() for name in parts[1].split(","))
    return f"ok {names} {parts[2]}"


# decide_legitimation_mode warns about every device string it cannot read.
logging.getLogger("s7commplus.legitimation").setLevel(logging.ERROR)


def legitimation_mode(raw: bytes) -> str:
    """The exchange s7commplus picks for a ServerSessionVersion, or "none"."""
    text = extract_session_version_string(raw)
    mode = decide_legitimation_mode(text) if text is not None else None
    return "none" if mode is None else mode.name.lower()


def notification(body: bytes) -> tuple[str, int]:
    """A notification body (from its opcode) in a V1 frame, as the oracle prints it."""
    n = parse_subscription_notification(b"\x72\x01" + struct.pack(">H", len(body)) + body)
    values = ",".join(f"{reference}={value.hex()}" for reference, value in sorted(n.values.items()))
    errors = ",".join(f"{reference}={status}" for reference, status in sorted(n.errors.items()))
    timestamp = "-" if n.timestamp_microseconds is None else n.timestamp_microseconds
    text = f"{n.subscription_id}:{n.credit_tick}:{n.sequence_number}:{timestamp}:{n.change_counter}:{values}:{errors}"
    return text, len(body) - len(n.trailing_data)


def seeds() -> list[tuple[str, bytes]]:
    out: list[tuple[str, bytes]] = []
    for value in [0, 1, 63, 64, 127, 128, 16383, 16384, 2**21, 2**28, 2**31, 2**32 - 1]:
        out.append(("u32", vlq.encode_uint32_vlq(value)))
    for value in [0, 1, 2**32, 2**49, 2**56 - 1, 2**56, 2**63, 2**64 - 1]:
        out.append(("u64", vlq.encode_uint64_vlq(value)))
    for value in [0, -1, 63, 64, -64, -65, 8191, -8192, 2**31 - 1, -(2**31)]:
        out.append(("i32", vlq.encode_int32_vlq(value)))
    for value in [0, -1, -64, 2**55 - 1, -(2**55), 2**63 - 1, -(2**63)]:
        out.append(("i64", vlq.encode_int64_vlq(value)))
    # Forms the encoders never write but both decoders accept: leading zero or sign
    # groups, and the nine-byte 64-bit form of small values (decodeUInt64_canonical,
    # decodeInt64_canonical).
    nine = bytes([0x80] * 8)
    for kind, hexed in [
        ("u32", "8005"), ("u32", "8080808005"),
        ("u64", "80808005"), ("u64", nine.hex() + "05"), ("u64", nine.hex() + "ff"),
        ("u64", "80808080808080" + "8100"),
        ("i32", "ff7f"), ("i32", "8005"),
        ("i64", "ff7f"), ("i64", nine.hex() + "05"), ("i64", "ff" * 9),
    ]:
        out.append((kind, bytes.fromhex(hexed)))
    typed = [
        (DataType.NULL, b""), (DataType.BOOL, b"\x01"), (DataType.USINT, b"\xab"), (DataType.UINT, b"\x12\x34"),
        (DataType.UDINT, struct.pack(">I", 0x12345678)), (DataType.ULINT, struct.pack(">Q", 2**60)),
        (DataType.SINT, b"\xf0"), (DataType.INT, b"\xff\xfe"), (DataType.DINT, struct.pack(">i", -100000)),
        (DataType.LINT, struct.pack(">q", -(2**60))), (DataType.BYTE, b"\x7f"), (DataType.WORD, b"\xbe\xef"),
        (DataType.DWORD, struct.pack(">I", 0xDEADBEEF)), (DataType.LWORD, struct.pack(">Q", 0x0123456789ABCDEF)),
        (DataType.REAL, struct.pack(">I", 0x3F800000)), (DataType.LREAL, struct.pack(">Q", 0x400921FB54442D18)),
        (DataType.TIMESTAMP, struct.pack(">Q", 0x0123456789ABCDEF)), (DataType.TIMESPAN, struct.pack(">q", -5)),
        (DataType.RID, struct.pack(">I", 0x8A0E0001)), (DataType.AID, struct.pack(">I", 2521)),
        (DataType.BLOB, b"\x01\x02\x03"), (DataType.WSTRING, b"hi"),
    ]
    for datatype, data in typed:
        out.append(("pvalue", encode_pvalue_typed(datatype, data)))
    # GetVarSubstreamed replies carrying a legitimation challenge: return value 0, an
    # optional zero marker, then a BLOB (flags 00, so it looks like a marker) or a
    # USINT array.
    challenge = bytes(range(1, 21)).hex()
    for hexed in ["0000001400" + "14" + challenge, "00001400" + "14" + challenge,
                  "00001402" + "14" + challenge, "00001002" + "14" + challenge,
                  "001002" + "14" + challenge]:
        out.append(("challenge", bytes.fromhex(hexed)))
    # Protection-level replies: a scalar UDInt after an optional zero marker.
    for hexed in ["00000004" + "03" + "00", "000004" + "01", "00000004" + "8100", "0000100214" + challenge]:
        out.append(("level", bytes.fromhex(hexed)))
    # ServerSessionVersions with a device string (element 319, a WString).
    for device in ["1;6ES7 512-1DK01-0AB0 ;V2.9", "1;6ES7 512-1DK01-0AB0 ;V3.1", "1;6ES7 215-1AG40-0XB0 ;V4.7",
                   "1;6ES7 212-1AE50-0XB0 ;V1.0", "1;6ES7 672-7FC01-0YA0;V21.9", "1;6ES7 SIM-01500-APLC;S4.1"]:
        paom = device.encode()
        out.append(("mode", bytes.fromhex("00170000013a823f0015") + bytes([len(paom)]) + paom + b"\x00"))
    for hexed in [GT_SCRATCH_VARTYPES, GT_TIME_VARTYPES, "0000", "0014" + "00000000" + "0900000000000000018ac000" + "08000800" + "0000"]:
        out.append(("vartypes", bytes.fromhex(hexed)))
    for hexed in [GT_SCRATCH_VARNAMES, "0000", "0005034142430000"]:
        out.append(("varnames", bytes.fromhex(hexed)))
    # Subscription notifications: header (opcode, id, three reserved words, credit tick,
    # VLQ sequence number), a change counter with or without a timestamp, then items.
    head = "33" + "00000001" + "000000000000" + "01" + "8102"
    for hexed in [
        head + "05" + "00",
        head + "0000000000000005" + "07" + "92000000010003" + "0102" + "13000000099b05000a7f" + "00",
        head + "05" + "92000000020014" + "00" + "03" + "aabbcc" + "0300000003" + "00",
        head + "05" + "9b8101" + "000e3f800000" + "92000000010015" + "02" + "6869" + "00" + "ff",
        head + "05" + "9201000000" + "0010" + "02" + "02" + "0102" + "00",
    ]:
        out.append(("notification", bytes.fromhex(hexed)))
    return out


def mutate(rng: random.Random, data: bytes) -> bytes:
    choice = rng.randrange(4)
    buffer = bytearray(data)
    if choice == 0 and buffer:
        buffer[rng.randrange(len(buffer))] = rng.randrange(256)
    elif choice == 1 and buffer:
        del buffer[rng.randrange(len(buffer)) :]
    elif choice == 2:
        buffer.insert(rng.randrange(len(buffer) + 1), rng.randrange(256))
    elif buffer:
        buffer[rng.randrange(len(buffer))] ^= 1 << rng.randrange(8)
    return bytes(buffer)


def python_decode(kind: str, data: bytes) -> str:
    try:
        value, consumed = PYTHON[kind](data, 0)
    except Exception:
        return "err"
    return f"ok {value} {consumed}"


def main() -> None:
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
    inputs: list[tuple[str, bytes]] = []
    for kind, seed in seeds():
        inputs.append((kind, seed))
        for _ in range(60):
            inputs.append((kind, mutate(rng, seed)))
    lean = subprocess.run(
        [str(ORACLE)], input="".join(f"{kind} {data.hex()}\n" for kind, data in inputs),
        capture_output=True, text=True, check=True, timeout=300,
    ).stdout.splitlines()
    if len(lean) != len(inputs):
        raise SystemExit(f"oracle answered {len(lean)} of {len(inputs)} inputs")
    counts: Counter[tuple[str, str]] = Counter()
    different: list[str] = []
    for (kind, data), lean_line in zip(inputs, lean):
        python_line = python_decode(kind, data)
        if kind == "varnames":
            lean_line = lean_varnames(lean_line)
        if lean_line.startswith("ok") and python_line.startswith("ok"):
            outcome = "both-accept-equal" if lean_line == python_line else "accept-different"
            if outcome == "accept-different":
                different.append(f"{kind} {data.hex()}: lean {lean_line} python {python_line}")
        elif lean_line == "err" and python_line == "err":
            outcome = "both-reject"
        elif lean_line == "err":
            outcome = "lean-rejects"
        else:
            outcome = "python-rejects"
        counts[(kind, outcome)] += 1
    print(f"{len(inputs)} inputs")
    for kind in PYTHON:
        row = ", ".join(f"{o} {counts[(kind, o)]}" for o in
                        ("both-accept-equal", "both-reject", "lean-rejects", "python-rejects", "accept-different"))
        print(f"  {kind:8} {row}")
    for line in different[:20]:
        print("  DIFFERENT", line)
    if different:
        raise SystemExit(f"{len(different)} inputs decode differently")


if __name__ == "__main__":
    main()
