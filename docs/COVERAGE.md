# Proof coverage

What lean-s7commplus proves and what it does not, in a form CI checks. The
[completeness contract](COMPLETENESS.md) says which features the client offers and how
far each is verified; this file tracks the proof gaps, so that they can only shrink.

`lake exe lean-s7commplus-axioms` prints the codec coverage and fails when:

- a codec (a definition whose name starts with `decode`, `encode` or `parse`, outside
  the CLI's argument parsing in `LeanS7CommPlus.Cli`) appears in the statement of no
  project theorem and is not listed below;
- a codec listed below now appears in a theorem: take it off the list;
- a name listed below is not a definition.

"Appears in a theorem" is a floor, not a guarantee: a decoder must still have the
round-trip and canonical-form (or leniency, or lossy) theorems the repository's rules ask
for. The list below is the work left at that floor.

## Codecs without a theorem

| Codec | Module | What is missing |
| --- | --- | --- |
| `LeanS7CommPlus.decodeVariableReply` | Identification | Lossy decoder of a GetVarSubstreamed reply: characterise the accepted payloads |
| `LeanS7CommPlus.decodeClockReply` | Identification | Lossy decoder of the PLC clock reply: characterise the accepted payloads |
| `LeanS7CommPlus.decodeImText` | Identification | The fields of an I&M record: follows from `decodeImRecord_encode` |
| `LeanS7CommPlus.decodeName` | Client | UTF-8 or UTF-16 name of a block: state which bytes pick which reading |
| `LeanS7CommPlus.encodeS7CommPlusConnectionRequest` | Client | The COTP connection request: its length and that lean-s7's COTP decoder reads it back |
| `LeanS7CommPlus.Subscription.encodeDeleteSubscription` | Subscription | Its exact layout, and that the object qualifier reads back |
| `LeanS7CommPlus.parseName` | Symbols | Tag-name parsing: rendering the steps of a name and parsing it back gives the steps |
| `LeanS7CommPlus.parsePaom` | TlsLegitimation | The device string: which strings give a model and firmware |

## Trust boundaries

What is not proved, by design or for now, and the evidence that stands in for a proof.

| Boundary | Modules | Evidence instead |
| --- | --- | --- |
| Cryptographic primitives: AES-128, AES-256-CBC, PRESENT-80, the curve ladder, the GF(2¹²⁸) checksum, SHA-1, SHA-256, HMAC | `Aes`, `Blob`, `KeyDerivation`, `Sha256` | Known-answer vectors from s7commplus, Python's `hashlib` and `hmac`, and RFC 4231; whole blobs byte for byte; real controllers accepting the keys. Only output sizes are proved |
| Tag-name resolution | `Symbols` | Every tag of every data block on three CPUs resolves as s7commplus's browse() gives it |
| The clients' IO, the CLI and the TLS package | `Client`, `Cli`, `tls/` | They read controller bytes only through the proved decoders; `integration/run.py`, `tls/integration.py` and runs on real controllers |
| Controller behaviour | named parameters such as `responseIntegrity` | The capture or hardware run cited where each is defined |
| TCP, and TLS 1.3 itself | Lean's `Std.Net`, tls13-lean over HACL* | Out of this repository's scope |
