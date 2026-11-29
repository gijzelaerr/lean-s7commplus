# lean-s7commplus TLS

An optional package that runs an S7CommPlus session over TLS 1.3, for S7-1200 from FW
V4.3 and S7-1500 from FW V2.9. It is a separate Lake package so that the library, its
proofs and its CI need no native dependency.

- `c/s7tls.c`: OpenSSL as a TLS 1.3 client over memory BIOs. The PLC carries TLS records
  in COTP data units after InitSSL, so the engine does not own the socket.
- `LeanS7CommPlusTls/Engine.lean`: the `@[extern]` bindings, the trusted boundary.
- `LeanS7CommPlusTls/Client.lean`: InitSSL, the handshake, CreateObject, SetupSession and
  V2 requests with IntegrityIds (`Session.sendV2` in the library, which is proved).
- `TlsCliMain.lean`: `lean-s7commplus-tls-cli`.

## Build

Linux only for now. It needs the OpenSSL 3 headers and a C compiler:

```console
sudo apt-get install libssl-dev gcc
cd tls
lake build
```

The system `libssl.so.3` and `libcrypto.so.3` are linked by path from
`/usr/lib/x86_64-linux-gnu`, with `--allow-shlib-undefined` because they need newer glibc
symbols than Lean's sysroot advertises; they resolve at run time from the system glibc.

## Use

```console
lean-s7commplus-tls-cli --pin SHA256HEX HOST 102 read DB START SIZE
lean-s7commplus-tls-cli --pin SHA256HEX HOST 102 write DB START HEX
lean-s7commplus-tls-cli --pin SHA256HEX HOST 102 browse
```

`--pin` checks the SHA-256 fingerprint of the PLC certificate (the DER bytes); TIA Portal
shows it, and `openssl x509 -fingerprint -sha256` prints it. `--insecure` accepts any
certificate and warns.

Not supported yet: legitimation (a password or a user) over TLS. A PLC is read, written
and browsed as far as its protection level allows without one.
