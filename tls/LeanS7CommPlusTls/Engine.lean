/-!
# A TLS 1.3 engine over caller-supplied bytes

The bindings to `c/s7tls.c`, OpenSSL with two memory BIOs. S7CommPlus carries TLS records
as the payload of COTP data units after InitSSL, so the engine must not own the socket:
the caller feeds it the records the PLC sent and drains the records to send. This is the
trusted boundary of the TLS session, as the MAC is for V3 frames; nothing here is proved.
-/

namespace LeanS7CommPlus.Tls

private opaque EnginePointed : NonemptyType

/-- An OpenSSL TLS 1.3 client. It does not verify the PLC's certificate chain: the
    caller pins the certificate (`Engine.peerCertificate`). -/
def Engine : Type := EnginePointed.type

instance : Nonempty Engine := EnginePointed.property

/-- A new engine before its handshake; `serverName` may be empty (no SNI). -/
@[extern "s7tls_new"]
opaque Engine.new (serverName : @& String) : IO Engine

@[extern "s7tls_handshake"]
private opaque Engine.handshakeStep (engine : @& Engine) : IO UInt8

/-- Run the handshake as far as the input allows: `true` when it is done. -/
def Engine.handshake (engine : Engine) : IO Bool := do
  pure ((← engine.handshakeStep) == 0)

/-- Give the engine records received from the PLC. -/
@[extern "s7tls_feed"]
opaque Engine.feed (engine : @& Engine) (data : @& ByteArray) : IO Unit

/-- Take the records the engine wants sent (possibly none). -/
@[extern "s7tls_drain"]
opaque Engine.drain (engine : @& Engine) : IO ByteArray

/-- Encrypt application data; its records wait for `drain`. -/
@[extern "s7tls_write"]
opaque Engine.write (engine : @& Engine) (data : @& ByteArray) : IO Unit

/-- Decrypt the application data the fed records complete (possibly none). -/
@[extern "s7tls_read"]
opaque Engine.read (engine : @& Engine) : IO ByteArray

/-- The PLC's certificate as DER; empty before the handshake. -/
@[extern "s7tls_peer_certificate"]
opaque Engine.peerCertificate (engine : @& Engine) : IO ByteArray

/-- The negotiated version and cipher suite. -/
@[extern "s7tls_description"]
opaque Engine.description (engine : @& Engine) : IO String

/-- `length` bytes of the RFC 8446 exporter for `label`, with no context. -/
@[extern "s7tls_export"]
opaque Engine.exportKeyingMaterial (engine : @& Engine) (label : @& String) (length : UInt32) :
    IO ByteArray

end LeanS7CommPlus.Tls
