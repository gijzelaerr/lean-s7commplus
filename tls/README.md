# lean-s7commplus TLS

An optional package that runs an S7CommPlus session over TLS 1.3, for S7-1200 from FW
V4.3 and S7-1500 from FW V2.9. It is a separate Lake package so that the library, its
proofs and its CI need no native dependency.

The TLS 1.3 client is [tls13-lean](https://github.com/gijzelaerr/tls13-lean) (Apache-2.0),
a sans-I/O state machine in Lean whose primitives come from HACL* (C). It offers
`TLS_AES_128_GCM_SHA256` and `TLS_CHACHA20_POLY1305_SHA256` with X25519 and P-256 key
shares, handles a HelloRetryRequest, checks the server's CertificateVerify signature and
provides the RFC 8446 exporter. It verifies no certificate chain here: PLC certificates
are self-signed or come from a project CA, so the client pins the leaf certificate.

- `LeanS7CommPlusTls/Engine.lean`: the engine over tls13-lean's client. The PLC carries
  TLS records in COTP data units after InitSSL, so the engine does not own the socket:
  it is fed the records the PLC sent and drained of the records to send.
- `LeanS7CommPlusTls/Client.lean`: InitSSL, the handshake, CreateObject, SetupSession and
  V2 requests with IntegrityIds (`Session.sendV2` in the library, which is proved).
- `TlsCliMain.lean`: `lean-s7commplus-tls-cli`.
- `integration.py`: the CLI against the Python s7commplus emulator with TLS.

## Build

Tested on Linux. tls13-lean compiles HACL* with the system C compiler, and the first
build downloads the pinned HACL* archive and checks its SHA-256, so it needs `cc`, `curl`,
`tar`, `sha256sum` (or `shasum`) and network access. No OpenSSL.

```console
cd tls
lake build
```

`lake-manifest.json` pins the tls13-lean commit; `lake update tls13-lean` moves it to
tls13-lean's current `main`.

## Use

```console
.lake/build/bin/lean-s7commplus-tls-cli --pin SHA256HEX HOST 102 read DB START SIZE
.lake/build/bin/lean-s7commplus-tls-cli --pin SHA256HEX HOST 102 write DB START HEX
.lake/build/bin/lean-s7commplus-tls-cli --pin SHA256HEX HOST 102 browse
```

`--pin` checks the SHA-256 fingerprint of the PLC certificate (the DER bytes); TIA Portal
shows it, and `openssl x509 -fingerprint -sha256` prints it. `--insecure` accepts any
certificate and warns.

## Test

```console
python -m pip install "s7commplus==0.3.0" cryptography
python integration.py
```

It makes a self-signed P-256 certificate, starts the emulator with TLS, and checks with the
right pin and with `--insecure` that the session opens over TLS 1.3, browses, and that a
write reaches the emulator; a wrong pin must fail before the session opens. The emulator
lays out its read and write replies differently from a real PLC over TLS, so decoding
those replies is checked on hardware only.

Not supported yet: legitimation (a password or a user) over TLS. A PLC is read, written
and browsed as far as its protection level allows without one.
