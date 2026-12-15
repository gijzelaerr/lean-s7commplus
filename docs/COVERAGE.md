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
| `LeanS7CommPlus.parseName` | Symbols | Tag-name parsing: rendering the steps of a name and parsing it back gives the steps |

## Trust boundaries

What is not proved, by design or for now, and the evidence that stands in for a proof.

| Boundary | Modules | Evidence instead |
| --- | --- | --- |
| Cryptographic primitives: AES-128, AES-256-CBC, PRESENT-80, the curve ladder, the GF(2¹²⁸) checksum, SHA-1, SHA-256, HMAC | `Aes`, `Blob`, `BlobAssurance`, `KeyDerivation`, `PresentAssurance`, `Sha256` | Known-answer vectors from s7commplus, Python's `hashlib` and `hmac`, and RFC 4231; whole blobs byte for byte; real controllers accepting the keys. Output sizes are proved, and that AES decryption undoes AES encryption, CBC decryption undoes CBC encryption and PKCS#7 unpadding undoes padding (`AesInverse`); HMAC is RFC 2104's construction and the SHA-256 padding FIPS 180-4's (`Sha256`); the SessionKey blob's layout and header fields for every draw (`BlobAssurance`); PRESENT's S-box and P-layer are permutations and its byte reversal an involution (`PresentAssurance`) |
| Tag-name resolution | `Symbols` | Every tag of every data block on three CPUs resolves as s7commplus's browse() gives it |
| The clients' IO, the CLI and the TLS package | `Client`, `Cli`, `tls/` | The batch loops are proved in a pure trace (`MultiAssurance`); the rest reads controller bytes only through the proved decoders; `integration/run.py`, `tls/integration.py` and runs on real controllers |
| Controller behaviour | named parameters such as `responseIntegrity` | The capture or hardware run cited where each is defined |
| TCP, and TLS 1.3 itself | Lean's `Std.Net`, tls13-lean over HACL* | Out of this repository's scope |
