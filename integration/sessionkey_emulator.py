"""The s7commplus emulator in SessionKey mode, as the integration tests run it.

The emulator writes the ServerSessionVersion struct id as a VLQ (`82 3a`), where a
real CPU 1214C writes a 4-byte word (`00 00 01 3a`, s7commplus#136). Python's client
reads past that, so the order string it should strip is never reached. This subclass
writes the struct the way the real controller does (s7commplus#151).

The 0.9.0 emulator has no protection level: it answers a GetVarSubStreamed of 1842 with the
session challenge. `ProtectedSessionKeyServer` is a test double that adds one, as a CPU
1211C FW V4.5.2 with an access-level password reports it to TIA Portal (a UDInt, level 3
before a legitimation; MMTEC capture of 2026-12-01). It cannot check a legitimation
answer, so it drops the level to 1 after any answer, or never (`drops=False`) to stand
for a refused password.
"""

import struct

from s7commplus.protocol import DataType, FunctionCode, ProtocolVersion
from s7commplus.server import S7CommPlusServer
from s7commplus.v1_session_key.key_derivation import derive_session_key
from s7commplus.vlq import decode_uint32_vlq, encode_uint32_vlq, encode_uint64_vlq

FINGERPRINT = "01:BD426B091F08731A"
CHALLENGE = bytes(range(20))
# The clients get key2 instead of drawing it; the emulator holds the session key that
# s7commplus derives from it and the challenge.
KEY2 = bytes(range(100, 124))
SESSION_KEY = derive_session_key(KEY2, CHALLENGE)


class SessionKeyServer(S7CommPlusServer):
    @staticmethod
    def _build_server_session_version_struct() -> bytes:
        paom = b"1;6ES7 215-1AG40-0XB0 ;V4.2"
        return (
            bytes([0x00, DataType.STRUCT])
            + struct.pack(">I", 314)
            + encode_uint32_vlq(315)
            + bytes([0x00, DataType.UDINT])
            + encode_uint32_vlq(ProtocolVersion.V1)
            + encode_uint32_vlq(319)
            + bytes([0x00, DataType.WSTRING])
            + encode_uint32_vlq(len(paom))
            + paom
            + bytes([0x00])
        )


EFFECTIVE_PROTECTION_LEVEL = 1842


class ProtectedSessionKeyServer(SessionKeyServer):
    """A SessionKey emulator that reports a protection level per session (see above)."""

    def __init__(self, *args: object, level: int = 3, drops: bool = True, **kwargs: object) -> None:
        super().__init__(*args, **kwargs)
        self.level = level
        self.drops = drops
        self.legitimated: set[int] = set()

    def _handle_get_var_substreamed(self, seq_num: int, session_id: int, request_data: bytes) -> bytes:
        try:
            address, _ = decode_uint32_vlq(request_data, 7)
        except ValueError:
            address = None
        if address != EFFECTIVE_PROTECTION_LEVEL:
            return super()._handle_get_var_substreamed(seq_num, session_id, request_data)
        level = 1 if session_id in self.legitimated else self.level
        response = self._build_response_header(FunctionCode.GET_VAR_SUBSTREAMED, seq_num)
        response += encode_uint64_vlq(0) + bytes([0x00, 0x00, DataType.UDINT]) + encode_uint32_vlq(level)
        return response + encode_uint32_vlq(0)  # the V1 zero IntegrityId field, as the base class

    def _handle_set_var_substreamed(self, seq_num: int, session_id: int, request_data: bytes) -> bytes:
        if self.drops:
            self.legitimated.add(session_id)
        return super()._handle_set_var_substreamed(seq_num, session_id, request_data)


def make_server(max_response_pdu: int | None = None, level: int | None = 3, drops: bool = True) -> SessionKeyServer:
    """The SessionKey emulator; with `level=None`, the stock one without a protection level."""
    arguments = dict(
        public_key_fingerprint=FINGERPRINT,
        session_challenge=CHALLENGE,
        session_key=SESSION_KEY,
        max_response_pdu=max_response_pdu,
    )
    if level is None:
        return SessionKeyServer(**arguments)
    return ProtectedSessionKeyServer(level=level, drops=drops, **arguments)
