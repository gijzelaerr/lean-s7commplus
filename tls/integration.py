"""The TLS CLI against the Python s7commplus emulator with TLS.

Makes a self-signed ECDSA P-256 certificate, starts the emulator with TLS (records in
COTP data units after InitSSL, as on a real S7-1500), and runs lean-s7commplus-tls-cli
against it with the right pin and with --insecure: the handshake, then CreateObject,
SetupSession and the protection-level read inside TLS, a browse, and a write the emulator
must apply. A wrong pin must fail before the session opens. The emulator's read and write
replies are laid out differently from a real PLC's over TLS, so the CLI's decoding of
them is checked on hardware, not here.

The emulator of s7commplus 0.3.0 cannot legitimate over TLS: its ServerSessionVersion
carries no device string, it answers the protection-level read with the session
challenge, and it answers SetVariable with the generic error. With it, --password must
fail cleanly. `LegitimatingServer` adds those three to it and checks each response
against s7commplus's own `build_legacy_response` and `build_new_response`, the latter
with the OMS secret from the emulator's side of the TLS session (its key log and the
RFC 8446 exporter). So a byte-exact response also confirms the client's exporter.

Run from tls/ after `lake build`.

usage: integration.py
"""

import datetime
import hashlib
import hmac
import os
import socket
import struct
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any, Optional

from cryptography import x509
from cryptography.hazmat.primitives import hashes, serialization
from cryptography.hazmat.primitives.asymmetric import ec
from cryptography.x509.oid import NameOID
from s7commplus.codec import decode_header
from s7commplus.legitimation import build_legacy_response, build_new_response
from s7commplus.protocol import DataType, FunctionCode
from s7commplus.server import S7CommPlusServer
from s7commplus.vlq import decode_uint32_vlq, encode_uint32_vlq, encode_uint64_vlq

CLI = Path(__file__).resolve().parent / ".lake" / "build" / "bin" / "lean-s7commplus-tls-cli"

SET_VARIABLE = 0x04F2
SERVER_SESSION_VERSION = 306
EFFECTIVE_PROTECTION_LEVEL = 1842
SERVER_SESSION_REQUEST = 303
SERVER_SESSION_RESPONSE = 304
LEGITIMATE = 1846
# How a CPU 1211C FW V4.7 refuses a wrong access-level password (s7commplus _handshake.py).
ACCESS_DENIED = 0x80008318FFFFFF9C


def self_signed(directory: Path) -> tuple[Path, Path, bytes]:
    """A P-256 key and certificate as PEM files, and the certificate's DER."""
    key = ec.generate_private_key(ec.SECP256R1())
    name = x509.Name([x509.NameAttribute(NameOID.COMMON_NAME, "lean-s7commplus test PLC")])
    now = datetime.datetime.now(datetime.timezone.utc)
    certificate = (
        x509.CertificateBuilder()
        .subject_name(name)
        .issuer_name(name)
        .public_key(key.public_key())
        .serial_number(x509.random_serial_number())
        .not_valid_before(now - datetime.timedelta(days=1))
        .not_valid_after(now + datetime.timedelta(days=1))
        .sign(key, hashes.SHA256())
    )
    key_path, cert_path = directory / "key.pem", directory / "cert.pem"
    key_path.write_bytes(
        key.private_bytes(serialization.Encoding.PEM, serialization.PrivateFormat.PKCS8, serialization.NoEncryption())
    )
    cert_path.write_bytes(certificate.public_bytes(serialization.Encoding.PEM))
    return key_path, cert_path, certificate.public_bytes(serialization.Encoding.DER)


def free_port() -> int:
    with socket.socket() as probe:
        probe.bind(("127.0.0.1", 0))
        return int(probe.getsockname()[1])


def cli(check: list[str], port: int, *args: str, options: tuple[str, ...] = ()) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [str(CLI), *check, *options, "127.0.0.1", str(port), *args],
        capture_output=True,
        text=True,
        timeout=60,
        check=False,
    )


def expect(condition: bool, message: str, result: subprocess.CompletedProcess[str] | None = None) -> None:
    if not condition:
        detail = f"\nstdout: {result.stdout}\nstderr: {result.stderr}" if result is not None else ""
        raise SystemExit(f"FAIL: {message}{detail}")
    print(f"ok: {message}")


def hkdf_expand_label(secret: bytes, label: bytes, context: bytes, length: int) -> bytes:
    """RFC 8446 section 7.1 HKDF-Expand-Label with SHA-256."""
    full_label = b"tls13 " + label
    info = struct.pack(">H", length) + bytes([len(full_label)]) + full_label + bytes([len(context)]) + context
    output, block, counter = b"", b"", 1
    while len(output) < length:
        block = hmac.new(secret, block + info + bytes([counter]), hashlib.sha256).digest()
        output += block
        counter += 1
    return output[:length]


def oms_secret(exporter_master_secret: bytes) -> bytes:
    """RFC 8446 section 7.5 exporter for EXPERIMENTAL_OMS, 32 bytes, no context. The
    client's suites both hash with SHA-256."""
    empty = hashlib.sha256(b"").digest()
    derived = hkdf_expand_label(exporter_master_secret, b"EXPERIMENTAL_OMS", empty, 32)
    return hkdf_expand_label(derived, b"exporter", empty, 32)


class LegitimatingServer(S7CommPlusServer):  # type: ignore[misc]
    """The 0.3.0 emulator with a device string, a protection level and SetVariable."""

    def __init__(self, device: str, password: str, user: str = "", level: int = 3) -> None:
        super().__init__()
        self.device = device
        self.password = password
        self.user = user
        self.level = level
        self.keylog: Optional[Path] = None
        self.challenge: Optional[bytes] = None
        self.responses: list[tuple[int, bool]] = []
        self._request = b""

    def _process_request(self, data: bytes, *args: Any, **kwargs: Any) -> Any:
        self._request = bytes(data)
        return super()._process_request(data, *args, **kwargs)

    def _handle_create_object(self, seq_num: int, request_data: bytes) -> bytes:
        response = super()._handle_create_object(seq_num, request_data)
        # Its last ServerSessionVersion is a bare UDInt; a real PLC sends a struct with
        # the device string (element 319).
        udint = encode_uint32_vlq(SERVER_SESSION_VERSION) + bytes([0x00, DataType.UDINT])
        udint += encode_uint32_vlq(self._protocol_version)
        at = response.rfind(udint)
        if at < 0:
            raise SystemExit("FAIL: the emulator's CreateObject reply has no ServerSessionVersion")
        paom = self.device.encode("utf-8")
        version = bytes([0x00, DataType.STRUCT]) + struct.pack(">I", 314)
        version += encode_uint32_vlq(319) + bytes([0x00, DataType.WSTRING]) + encode_uint32_vlq(len(paom)) + paom
        version += b"\x00"
        return response[:at] + encode_uint32_vlq(SERVER_SESSION_VERSION) + version + response[at + len(udint) :]

    def _handle_get_var_substreamed(self, seq_num: int, session_id: int, request_data: bytes) -> bytes:
        # [object id][20 04 01][address]...
        address, _ = decode_uint32_vlq(request_data, 7)
        header = self._build_response_header(FunctionCode.GET_VAR_SUBSTREAMED, seq_num) + encode_uint64_vlq(0) + b"\x00"
        if address == EFFECTIVE_PROTECTION_LEVEL:
            return header + bytes([0x00, DataType.UDINT]) + encode_uint32_vlq(self.level)
        if address == SERVER_SESSION_REQUEST:
            self.challenge = os.urandom(20)
            return header + bytes([0x10, DataType.USINT]) + encode_uint32_vlq(20) + self.challenge
        return bytes(super()._handle_get_var_substreamed(seq_num, session_id, request_data))

    def oms_secret(self) -> bytes:
        assert self.keylog is not None
        secrets = [line.split() for line in self.keylog.read_text().splitlines() if line.startswith("EXPORTER_SECRET ")]
        return oms_secret(bytes.fromhex(secrets[-1][2]))

    def _build_error_response(self, seq_num: int, session_id: int, function_code: int) -> bytes:
        if function_code != SET_VARIABLE:
            return bytes(super()._build_error_response(seq_num, session_id, function_code))
        _, length, consumed = decode_header(self._request)
        data = self._request[consumed : consumed + length][14:]
        # [object id][count][address][value]
        _, used = decode_uint32_vlq(data, 4)
        address, more = decode_uint32_vlq(data, 4 + used)
        offset = 4 + used + more
        if address == SERVER_SESSION_RESPONSE and data[offset : offset + 2] == bytes([0x10, DataType.USINT]):
            offset += 2
            expected = build_legacy_response(self.password, self.challenge or b"")
        elif address == LEGITIMATE and data[offset : offset + 3] == bytes([0x00, DataType.BLOB, 0x00]):
            offset += 3
            expected = build_new_response(self.password, self.challenge or b"", self.oms_secret(), self.user)
        else:
            expected = None
        size, used = decode_uint32_vlq(data, offset)
        accepted = expected is not None and data[offset + used : offset + used + size] == expected
        self.responses.append((address, accepted))
        if accepted:
            self.level = 1
        response = self._build_response_header(SET_VARIABLE, seq_num)
        return bytes(response + encode_uint64_vlq(0 if accepted else ACCESS_DENIED) + struct.pack(">I", 0))


def legitimation(directory: Path, key_path: Path, cert_path: Path) -> None:
    """--password and --user against `LegitimatingServer`, and against the stock emulator."""
    legacy_device = "1;6ES7 512-1DK01-0AB0 ;V2.9"
    new_device = "1;6ES7 512-1DK01-0AB0 ;V3.1"
    cases: list[tuple[str, str, str, str, int, tuple[str, ...], int, str, list[tuple[int, bool]]]] = [
        # label, device, server password, server user, level, CLI options, exit, stderr, responses
        (
            "legacy",
            legacy_device,
            "secret",
            "",
            3,
            ("--password", "secret"),
            0,
            "legitimated (legacy), protection level 3 -> 1",
            [(SERVER_SESSION_RESPONSE, True)],
        ),
        (
            "legacy with a user",
            legacy_device,
            "secret",
            "",
            3,
            ("--password", "secret", "--user", "admin"),
            0,
            "--user was not sent",
            [(SERVER_SESSION_RESPONSE, True)],
        ),
        (
            "new",
            new_device,
            "secret",
            "",
            3,
            ("--password", "secret"),
            0,
            "legitimated (new), protection level 3 -> 1",
            [(LEGITIMATE, True)],
        ),
        (
            "new with a user",
            new_device,
            "sécret",
            "admin",
            4,
            ("--user", "admin", "--password", "sécret"),
            0,
            "legitimated (new), protection level 4 -> 1",
            [(LEGITIMATE, True)],
        ),
        (
            "new with a wrong password",
            new_device,
            "secret",
            "admin",
            3,
            ("--password", "wrong", "--user", "admin"),
            1,
            "wrong password",
            [(LEGITIMATE, False)],
        ),
        (
            "legacy with a wrong password",
            legacy_device,
            "secret",
            "",
            3,
            ("--password", "wrong"),
            1,
            "wrong password",
            [(SERVER_SESSION_RESPONSE, False)],
        ),
        (
            "full access",
            new_device,
            "secret",
            "",
            1,
            ("--password", "secret"),
            0,
            "not legitimated: the PLC grants full access (protection level 1)",
            [],
        ),
        (
            "firmware without legitimation",
            "1;6ES7 215-1AG40-0XB0 ;V4.2",
            "secret",
            "",
            3,
            ("--password", "secret"),
            1,
            "PLC firmware version does not support legitimation",
            [],
        ),
    ]
    for label, device, password, user, level, options, code, message, responses in cases:
        server = LegitimatingServer(device, password, user, level)
        server.register_raw_db(1, bytearray(range(16)))
        port = free_port()
        server.start(port=port, use_tls=True, tls_cert=str(cert_path), tls_key=str(key_path))
        server.keylog = directory / f"keylog-{port}"
        server._ssl_context.keylog_filename = str(server.keylog)
        try:
            result = cli(["--insecure"], port, "browse", options=options)
            expect(result.returncode == code, f"{label}: exits {code}", result)
            expect(message in result.stderr, f"{label}: reports {message!r}", result)
            expect(server.responses == responses, f"{label}: the emulator got the expected response", result)
            if not responses:
                expect(server.challenge is None, f"{label}: no challenge is read", result)
        finally:
            server.stop()

    stock = S7CommPlusServer()
    port = free_port()
    stock.start(port=port, use_tls=True, tls_cert=str(cert_path), tls_key=str(key_path))
    try:
        result = cli(["--insecure"], port, "browse", options=("--password", "secret"))
        expect(result.returncode == 1, "stock emulator: --password exits 1", result)
        expect(
            "does not report a protection level" in result.stderr,
            "stock emulator: its protection level is unreadable",
            result,
        )
    finally:
        stock.stop()
    lone = cli(["--insecure"], 102, "browse", options=("--user", "admin"))
    expect(lone.returncode == 2 and "--user needs --password" in lone.stderr, "--user needs --password", lone)


def main() -> None:
    with tempfile.TemporaryDirectory() as temporary:
        key_path, cert_path, der = self_signed(Path(temporary))
        pin = hashlib.sha256(der).hexdigest()
        server = S7CommPlusServer()
        server.register_raw_db(1, bytearray(range(16)))
        server.register_raw_db(7, bytearray(4))
        port = free_port()
        server.start(port=port, use_tls=True, tls_cert=str(cert_path), tls_key=str(key_path))
        try:
            for check in (["--pin", pin], ["--insecure"]):
                label = check[0]
                browse = cli(check, port, "browse")
                expect(browse.returncode == 0, f"{label}: browse exits 0", browse)
                expect("connected over TLSv1.3" in browse.stderr, f"{label}: the session runs over TLS 1.3", browse)
                if label == "--insecure":
                    expect("warning: --insecure" in browse.stderr, "--insecure warns", browse)
                # The emulator's read and write replies have no fill bytes after the
                # IntegrityId, which a real PLC sends over TLS, so the CLI rejects the
                # reply; the request itself must still reach the emulator intact.
                value = "deadbeef" if label == "--pin" else "01020304"
                write = cli(check, port, "write", "7", "0", value)
                expect("connected over TLSv1.3" in write.stderr, f"{label}: write connects over TLS 1.3", write)
                data = bytes(server.get_db(7).data)
                expect(data.hex() == value, f"{label}: the emulator's DB7 holds {value}", write)
                # Two items in one SetMultiVariables request: both reach the emulator.
                multi = cli(check, port, "write-multi", f"7:0:{value[4:]}", f"1:14:{value[:4]}")
                expect("connected over TLSv1.3" in multi.stderr, f"{label}: write-multi connects over TLS 1.3", multi)
                expect(
                    bytes(server.get_db(7).data)[:2].hex() == value[4:] and bytes(server.get_db(1).data)[14:].hex() == value[:4],
                    f"{label}: write-multi wrote both items",
                    multi,
                )
            wrong = cli(["--pin", "00" * 32], port, "browse")
            expect(wrong.returncode == 1, "a wrong pin exits 1", wrong)
            expect("does not match the pinned fingerprint" in wrong.stderr, "a wrong pin is reported", wrong)
            expect(wrong.stdout == "", "a wrong pin reads nothing", wrong)
        finally:
            server.stop()
        legitimation(Path(temporary), key_path, cert_path)
    print("all TLS integration checks passed")


if __name__ == "__main__":
    sys.exit(main())
