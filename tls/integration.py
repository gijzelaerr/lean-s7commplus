"""The TLS CLI against the Python s7commplus emulator with TLS.

Makes a self-signed ECDSA P-256 certificate, starts the emulator with TLS (records in
COTP data units after InitSSL, as on a real S7-1500), and runs lean-s7commplus-tls-cli
against it with the right pin and with --insecure: the handshake, then CreateObject,
SetupSession and the protection-level read inside TLS, a browse, and a write the emulator
must apply. A wrong pin must fail before the session opens. The emulator's read and write
replies are laid out differently from a real PLC's over TLS, so the CLI's decoding of
them is checked on hardware, not here. Run from tls/ after `lake build`.

usage: integration.py
"""

import datetime
import hashlib
import socket
import subprocess
import sys
import tempfile
from pathlib import Path

from cryptography import x509
from cryptography.hazmat.primitives import hashes, serialization
from cryptography.hazmat.primitives.asymmetric import ec
from cryptography.x509.oid import NameOID
from s7commplus.server import S7CommPlusServer

CLI = Path(__file__).resolve().parent / ".lake" / "build" / "bin" / "lean-s7commplus-tls-cli"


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


def cli(check: list[str], port: int, *args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [str(CLI), *check, "127.0.0.1", str(port), *args], capture_output=True, text=True, timeout=60, check=False
    )


def expect(condition: bool, message: str, result: subprocess.CompletedProcess[str] | None = None) -> None:
    if not condition:
        detail = f"\nstdout: {result.stdout}\nstderr: {result.stderr}" if result is not None else ""
        raise SystemExit(f"FAIL: {message}{detail}")
    print(f"ok: {message}")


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
            wrong = cli(["--pin", "00" * 32], port, "browse")
            expect(wrong.returncode == 1, "a wrong pin exits 1", wrong)
            expect("does not match the pinned fingerprint" in wrong.stderr, "a wrong pin is reported", wrong)
            expect(wrong.stdout == "", "a wrong pin reads nothing", wrong)
        finally:
            server.stop()
    print("all TLS integration checks passed")


if __name__ == "__main__":
    sys.exit(main())
