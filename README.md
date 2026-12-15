# lean-s7commplus

An exploratory Lean 4 implementation of the Siemens S7CommPlus protocol, the
protocol used by S7-1200 and S7-1500 controllers for optimized and symbolic
access. It aims for machine-checked properties at the protocol boundaries:
round trips, exact lengths, and canonical decoding.

## Status

Plain V1 is done: codecs, sessions and a client that reads, writes and browses data
blocks on the Python emulator, with whole and with fragmented replies. V3 integrity
framing and IntegrityIds are proved relative to an abstract MAC and run with a
pure-Lean HMAC-SHA256 that matches Python's `hashlib`. The V1 SessionKey handshake is
implemented: the client builds the encrypted blob, derives the session key and
legitimates with a password, renews the key, and the session runs live against the
emulator. TLS is optional: the `tls/` package runs an S7CommPlus session over TLS 1.3
with the pure-Lean TLS 1.3 client of [tls13-lean](https://github.com/gijzelaerr/tls13-lean)
(HACL* primitives in C; Linux, see [tls/README.md](tls/README.md)). With it, the CLI has
browsed, read and written (a scratch DB) a CPU 1511-1 PN on FW V2.9.9 and a CPU 1512SP F-1 PN
on FW V3.0.3, both negotiating TLS_AES_128_GCM_SHA256, and refused a wrong certificate pin
(2026-11-30). With the earlier OpenSSL engine it has read data blocks from an S7-1200 FW V4.7 and S7-1500s at FW V2.9, V3.0 and V4.1, and written
and browsed them on V2.9 and V3.0. PLCSIM's
key family is not supported. One real controller, a CPU
1512SP F-1 PN on FW V2.6.1 (key family 00), has accepted a Lean-built SessionKey: the
client browses, reads, writes and renews the key there (2026-11-29, see the plan's
phase 10), and so have a CPU 1211C on FW V4.5.2 configured as V4.2 (key family 01, phase
11) and, since the plain session leaves out InitSSL (#37), a CPU 1511-1 PN on FW V2.9.9
without TLS (key family 00). On 2026-12-06 that CPU 1211C, protected by an access-level
password, accepted a Lean-built legitimation answer and refused a wrong password (#47). Over
TLS, a CPU 1512SP F-1 PN on FW V4.1.6 configured as V3.0 accepted the legacy legitimation
and refused a wrong password; the new exchange (`--user`) has not met a controller. The
[implementation plan](docs/plans/implementation.md) describes the layers, the phases,
the results, what remains, and the open decisions. [The completeness contract](docs/COMPLETENESS.md) lists
what has to hold before the client is called complete, and what is out of scope.

Implemented and proved so far:

- **Unsigned VLQ** (`LeanS7CommPlus.Vlq`). `Vlq.decodeUInt32_encodeUInt32` and
  `Vlq.decodeUInt64_encodeUInt64`: decoding the encoding of any value, inside
  arbitrary surrounding bytes, returns it and consumes exactly its encoding.
  `Vlq.encodeUInt32_size` and `Vlq.encodeUInt64_size`: one to five and one to nine
  bytes. `Vlq.decodeUInt32_canonical`: the only non-minimal input the decoder
  accepts is the minimal encoding preceded by `0x80` bytes (leading zero groups).
  `Vlq.decodeUInt64_canonical`: a 64-bit VLQ is either that short form or the
  nine-byte form `encodeUInt64Long`, eight continuation groups and a ninth byte
  carrying eight bits. The encoder uses the long form from 2⁵⁶ up, but the decoder,
  like the Python reference, accepts it for every value: `80 80 80 80 80 80 80 80 05`
  is 5. `Vlq.decodeUInt32_encodeNatPadded`, `Vlq.decodeUInt64_encodeNatPadded` and
  `Vlq.decodeUInt64_encodeUInt64Long`: all of these forms are accepted, so the
  canonical theorems describe what the decoders accept (the exact group bounds are
  below).
- **Signed VLQ** (`LeanS7CommPlus.VlqSigned`). `Vlq.decodeInt32_encodeInt32` and
  `Vlq.decodeInt64_encodeInt64`: round trips inside arbitrary surrounding bytes.
  `Vlq.decodeInt32_canonical`: the accepted bytes are exactly the two's-complement
  pattern of the value over the number of groups read; the group count is the only
  freedom. `Vlq.decodeInt64_canonical`: the same over one to eight groups, or the
  nine-byte form `encodeInt64Long` of the 64-bit pattern, accepted for every value
  (`Vlq.decodeInt64_encodeInt64Long`). `Vlq.decodeInt32_encodeSignedGroups` and
  `Vlq.decodeInt64_encodeSignedGroups`: any group count that leaves room for the sign
  is accepted, not only the encoder's.
- **VLQ lengths and exact acceptance** (`LeanS7CommPlus.VlqAssurance`).
  `Vlq.encodeUInt32_size_eq`, `Vlq.encodeUInt64_size_eq`, `Vlq.encodeInt32_size_eq` and
  `Vlq.encodeInt64_size_eq`: the exact encoded length as a closed form of the value;
  `Vlq.encodeInt32_size` and `Vlq.encodeInt64_size`: one to five and one to nine bytes.
  `Vlq.uint32Length_minimal`, `Vlq.uint64Length_minimal`, `Vlq.decodeUInt32_minimal` and
  `Vlq.decodeUInt64_minimal`: the unsigned encoders are shortest, and no accepted input
  is shorter. `Vlq.int32Length_minimal`, `Vlq.int64Length_minimal`,
  `Vlq.decodeInt32_minimal` and `Vlq.decodeInt64_minimal`: the same for the signed
  encoders, which write the shortest form as a PLC does (`Vlq.encodeInt32_neg64`: -64
  is `40`; `Vlq.encodeInt64_neg2pow55_size`: -2⁵⁵ takes eight groups). The longer forms
  s7commplus sent before gijzelaerr/s7commplus#272 still decode
  (`Vlq.decodeInt32_neg64_long`: `ff 40` is -64; `Vlq.decodeInt64_neg2pow55_long`). `Vlq.decodeUInt32_eq_ok_iff`, `Vlq.decodeUInt64_eq_ok_iff`,
  `Vlq.decodeInt32_eq_ok_iff` and `Vlq.decodeInt64_eq_ok_iff`: the exact accepted sets,
  every group form whose groups hold the value (up to five or eight groups, including
  over-long forms such as `80 00` for 0, `Vlq.decodeUInt32_overlong_zero`) and, for 64
  bits, the nine-byte form. The signed sets include -64·128ⁿ⁻¹ in n groups, which
  `Vlq.decodeInt32_encodeSignedGroups_fits` and `Vlq.decodeInt64_encodeSignedGroups_fits`
  accept. `Vlq.decodeUInt32_canonical_of_size`, `Vlq.decodeUInt64_canonical_of_size`,
  `Vlq.decodeInt32_canonical_of_size` and `Vlq.decodeInt64_canonical_of_size`: an
  accepted input as long as the encoder's output is that output.
  `Vlq.decodeUInt64_of_readGroupsThenByte` and `Vlq.decodeInt64_of_readGroupsThenByte`:
  the 64-bit range checks never reject. `Vlq.decodeUInt64_le_size`,
  `Vlq.decodeInt32_le_size` and `Vlq.decodeInt64_le_size`: a read never ends past the
  data. The tests run the codecs against 231 encode and
  39 decode vectors produced by s7commplus's `vlq.py`.
- **Scalar PValues** (`LeanS7CommPlus.PValue`): all 22 scalar datatypes, BLOB (plain,
  root id 0 or 1, and type-safe, root id 2 or more with its eight-byte header and flags
  `0x02`, `0x03` or `0x83`, as s7commplus's codec reads it) and
  WSTRING. `decodePValue_encode`: decoding the encoding of any value, inside
  arbitrary surrounding bytes, returns it and consumes exactly its encoding.
  `decodePValue_canonical`: an accepted PValue is a zero flags byte, the datatype of
  the decoded value and its value bytes in `PValue.BodyForm`: the encoder's bytes,
  except that each VLQ field (the VLQ integers, the BLOB root, the BLOB and WSTRING
  lengths) may take any form the VLQ theorems allow. Fixed-width fields, REAL and
  LREAL included, are kept as raw bits. `PValue.bodyForm_encodeBody`: the encoder's
  own bytes are one of those forms.
- **Object trees** (`LeanS7CommPlus.Tree`): objects, attributes, relations, fixed-size
  arrays, arrays of BLOBs (flags `0x10`), sparse BLOB and WSTRING arrays (flags `0x40`, a
  nonzero key per entry and a closing key 0) and nested structs, read as a flat item sequence with a stack.
  `decodeValue_encode` and `decodeTree_encode`: any well-nested tree, inside arbitrary
  surrounding bytes, decodes to exactly its items. `decodeTree_canonical`: an accepted
  tree is a well-nested item sequence that closes the outermost object (`Closes [] items`),
  and its bytes are the items' accepted forms back to back (`ItemsForm`). Tags, struct
  headers, big-endian ids and array flags are exact; the only freedom is the VLQ fields
  and the PValues inside. `itemsForm_encodeItems`: the encoder's bytes are one of those
  forms. The CreateObject request and reply
  trees of the CPU 1214C session decode and re-encode byte for byte.
- **Message headers and the integrity envelope** (`LeanS7CommPlus.Message`): the
  14-byte request header, the 10-byte response header, and the V3 envelope (`0x20`,
  32-byte digest, message). Round trips (`decodeRequestHeader_encode`,
  `decodeResponseHeader_encode`, `decodeIntegrityEnvelope_encode`) and canonical
  forms: `decodeRequestHeader_canonical` and `decodeResponseHeader_canonical` (only
  the two reserved words are ignored) and `decodeIntegrityEnvelope_canonical`
  (strict). Every frame of the CPU 1214C session decodes to its header.
- **GetMultiVariables** (`LeanS7CommPlus.Access`): item addresses, the object qualifier
  (fixed and VLQ forms), the request payload with an optional IntegrityId before the
  fill, and the reply's value and error lists. `decodeReadRequest_encode` and
  `decodeReadReply_encode`: round trips. The read of the CPU 1214C session and the
  four S7-1500 partial-failure replies decode and re-encode byte for byte.
  `decodeReadRequest_canonical`: an accepted request payload is exactly an accepted body,
  the IntegrityId when one is expected, and four zero fill bytes; the body's zero word,
  field count and qualifier prefix are exact, and only VLQ fields have freedom.
  `decodeReadReply_canonical`: a return value, then value and error lists, each ended
  by item number 0 in any VLQ form.
- **Subscription notifications** (`LeanS7CommPlus.Notification`): the unsolicited
  Notification (opcode `0x33`) of a data subscription: subscription id, reserved words,
  credit tick, sequence number, optional timestamp, change counter and the items (a
  value with a `UInt32` or VLQ reference, or a failed item), ended by status `0x00`.
  `decodeNotification_encode`: round trip inside arbitrary surrounding bytes.
  `decodeNotification_canonical`: an accepted notification is exactly its fields in
  `Notification.Form`; only the VLQ fields and the values inside have freedom. The
  differential fuzzer runs it against s7commplus's subscription parser,
  which is more lenient (no terminator needed, last of two items with one reference wins).
- **Subscription requests** (`LeanS7CommPlus.Subscription`): the CreateObject payload of a
  data subscription and its DeleteObject payload, as s7commplus's subscription module builds
  them; the fuzzer checks both byte for byte
  on random subscriptions. The reference list (a UDInt array of the change counter and,
  per variable, its reference id, access area, symbol CRC, sub-area and LIDs) has a strict
  decoder. `Subscription.decodeReferenceList_encode`: round trip inside arbitrary surrounding
  bytes, and `Subscription.decodeReferenceList_encodeSubscriptionRequest` reads it back out
  of the whole payload. `Subscription.decodeReferenceList_canonical`: an accepted list is
  exactly its values in `Subscription.UDIntArrayForm`, each VLQ in any 32-bit form. The
  differential fuzzer runs it against s7commplus's emulator, which is more lenient (it
  ignores the array flags, the reserved words, the high halves of the headers and values
  left over).
- **CPU operating state** (`LeanS7CommPlus.CpuState`): RUN, STOP or UNKNOWN from the
  object tree of an EXPLORE of the CPU execution unit, by s7commplus's rules: the
  operating-state struct decides when present (8 RUN, 4 STOP on PLCSIM Advanced, a named
  parameter), otherwise the two cycle-load attributes, only when they agree.
  `cpuState_run_iff` and `cpuState_stop_iff` state exactly when each answer is given. The
  three PLCSIM captures decode as RUN, RUN and STOP, the CLI's `cpu-state` reads it, and
  the differential fuzzer compares it with s7commplus's `get_cpu_state()` reading.
- **Block properties** (`LeanS7CommPlus.BlockProperties`): the name, number, language,
  memory sizes, change and load times, titles and comments by language, type info and
  block type that TIA Portal shows for a block, from the object tree of an EXPLORE of the
  block, and a data block's kind from its type info when it has no IdentES document (that
  document is zlib-compressed XML and not modelled). `objectAttributes_block` and
  `directAttributes_nested`: the block's own attributes are read back and the objects
  inside it skipped; `kindOfTypeInfo_global_iff`, `kindOfTypeInfo_instance_iff` and
  `kindOfTypeInfo_udt_iff` state when each kind is given. Five replies of a CPU 1512SP
  F-1 PN FW V1.8.4 (`fixtures/s7-1500-v1.8-block-properties.json`) seed the differential
  fuzzer against s7commplus's block-properties parser, and the CLI's `block-properties`
  reads them from the emulator.
- **Device identification** (`LeanS7CommPlus.Identification`): the GetVarSubstreamed
  replies TIA Portal reads for a CPU's identity, as the datatype and the value bytes
  s7commplus's variable-reply parser returns; the PLC clock as a Timestamp in nanoseconds;
  and the PROFINET I&M0 to I&M3 records (block type, length and version, then fixed-width
  fields): order and serial number, hardware revision and firmware version from I&M0, the
  plant designation, location, installation date and additional information from I&M1 to
  I&M3. `decodeImRecord_encode` and `decodeImRecord_canonical`: an I&M record is read back
  field by field and is the only input that decodes to it; `decodeIm0_encode`: so is an
  I&M0's identification. The replies of a CPU 1512SP F-1 PN FW V1.8.4 and a refusal of a
  CPU 1211C FW V4.5.2 are unit tests and seed the differential fuzzer against s7commplus's
  identification parsers. `PlcSession.readIdentification` reads the four records and the
  module name as s7commplus's `read_identification()` does, leaving out a field whose read
  the controller refused, and `PlcSession.readClock` reads the clock; the CLI's `identify`
  and `clock` print them, checked against the emulator.
- **Alarm notifications** (`LeanS7CommPlus.Alarm`): a notification head without values
  and, when the next byte is not 0, the alarm subscription id, a reserved word, the return
  value `0x81` and the alarm objects as object trees. `decodeAlarmNotification_encode`:
  round trip, when what follows the notification cannot be read as more of it
  (`AlarmNotification.Stops`). `decodeAlarmNotification_canonical`: an accepted alarm
  notification is exactly its parts in `AlarmNotification.Form`. The differential fuzzer
  compares the alarm fields s7commplus reports (subscription, sequence, timestamp, and
  each alarm's id, state, domain, message type and sequence counter).
- **SetMultiVariables and per-item read results** (`LeanS7CommPlus.Write`): the write
  request (addresses, values numbered from 1, qualifier, fill) and reply, with round
  trips `decodeWriteRequest_encode` and `decodeWriteReply_encode`.
  `decodeWriteRequest_canonical`: an accepted request payload is exactly an accepted
  body (values numbered from 1, each number in any VLQ form, then a single `00` byte),
  the IntegrityId when one is expected, and four zero fill bytes.
  `decodeWriteReply_canonical`: a return value and an error list. `ReadReply.results`
  turns a read reply into one value or error per requested item, and
  `ReadReply.results_spec` proves it sound: one result per item, a value only from the
  value list with no error for that item, an error only from the error list.
- **Several items per request** (`LeanS7CommPlus.Batch`, `LeanS7CommPlus.Multi`): a
  batch of reads or writes goes out in as few requests as s7commplus's limits allow (50
  items and 900 frame bytes by default, `BatchLimits`), split as s7commplus
  `_request_chunks` splits it, and an item too large for any request is refused before
  anything is sent. `planRequests_spec`: the requests hold the items in order, none is
  empty, and each stays within both limits. `readBatch_one_per_item` and
  `writeBatch_one_per_item`: the merged replies give one result per requested item, in
  request order, each the reply's own result for that item (`ReadReply.itemResults_spec`,
  `WriteReply.itemErrors_spec`). A write reply is read as s7commplus reads it: per item
  for a zero return value or an S7-1500 partial error, otherwise the request is refused
  as a whole. `Client.readDbMulti`, `writeDbMulti`, `readSymbolicMulti`,
  `writeSymbolicMulti`, `readTags` and `writeTags` (with the PValue type given), and
  `TlsClient.readDbMulti` and `writeDbMulti`, use them. The payloads and splits equal
  s7commplus's byte for byte.
- **Plain V1 sessions and a client** (`LeanS7CommPlus.Session`, `LeanS7CommPlus.Client`):
  the session requests (InitSSL, CreateObject, SetupSession, reads, writes, EXPLORE),
  byte for byte those of the Python client, and the state machine that orders them.
  `Session.send_spec`, `Session.receive_spec`, `Phase.after_spec`,
  `Session.initSsl_only_before_createObject` and `Session.ready_only_after_setup`:
  requests go out only in their phase with increasing sequence numbers, a reply is
  accepted only if it answers the outstanding request, InitSSL (sent only before TLS)
  can only come before CreateObject, and data requests need a completed SetupSession. `lean-s7commplus-cli` connects to the
  Python emulator and reads, writes and browses data blocks.
- **SessionKey sessions, wire layer** (`LeanS7CommPlus.SessionKey`,
  `LeanS7CommPlus.KeyedSession`): the SecurityKey struct (`decodeSecurityKey_encode`,
  through the proved tree codec), the SessionKey setup, the activation and the
  protection-level read, and keyed sessions that seal every request with HMAC-SHA256
  and the next IntegrityId of its counter (`Session.sendKeyed_spec`,
  `Session.sendKeyed_opens`, `Session.sendKeyed_counter`) and accept a reply only if it
  is the state-resume sealing of its message (`Keyed.openReply_sound`). The real CPU
  1214C SetupSession, activation and protection-level read re-encode byte for byte;
  against the emulator, every request frame equals the Python client's, tags included.
  The public-key table and key ids derive from HarpoS7 (MIT, `LICENSE-HarpoS7`).
- **SessionKey key derivation** (`LeanS7CommPlus.KeyDerivation`): the challenge
  fingerprint (a 13-round SPN on AES's inverse S-box), the session key
  (`deriveSessionKey`), and the challenge, seed and legitimation keys, ported from
  s7commplus and HarpoS7 and checked against s7commplus on known-answer vectors,
  including the key ids of all 25 bundled public keys.
- **The SessionKey blob** (`LeanS7CommPlus.Aes`, `LeanS7CommPlus.Blob`): AES-128, the
  PRESENT-80 variant, the x-only ladder on the 160-bit curve, the GF(2¹²⁸) checksum,
  and the 180-byte blob of families 00 and 01 as a pure function of the random draws
  (`buildRealPlcBlob`). Three whole blobs equal s7commplus's byte for byte, and the real
  CPU 1214C blob's header matches. `lean-s7commplus-cli --sessionkey` opens a
  SessionKey session with all draws random.
- **Legitimation** (`LeanS7CommPlus.Legitimation`, SHA-1 in `LeanS7CommPlus.Sha256`): the
  248-byte answer to the address-303 challenge, a second authenticator round over
  `SHA-1(password) ‖ challenge`, and its request messages. In a recorded s7commplus
  session with the password `secret`, the Lean setup (with a Lean-built blob),
  challenge read and answer frames equal Python's byte for byte. `--password PW`
  legitimates a session.
- **Legitimation over TLS** (`LeanS7CommPlus.TlsLegitimation`, AES-256-CBC in
  `LeanS7CommPlus.Aes`): the legacy (SHA-1 XOR) and new (AES-256-CBC under the TLS
  exporter secret, with an optional user name) exchanges, picked from the firmware, and the
  check that the protection level dropped. `legitimate` reproduces s7commplus's recorded
  `authenticate()` requests byte for byte. `decodeProtectionLevel_canonical`,
  `legitimationVerdict_accepted`, `legitimationOutcome_ok_iff` and `Aes.pkcs7Pad_size`.
  `legitimate_omsSecret_after_response`: once a new-mode answer was sent, the OMS secret
  rolls whether the PLC accepted or refused it, as the PLC's own key does.
- **The client's reply parsing** (phase 9a). The client's IO code now reads controller
  bytes only through named pure functions: `splitResponse_canonical` (a response is its
  header and exactly the payload returned), `decodeReturnValue_canonical`,
  `decodeTrees_canonical` (consecutive EXPLORE trees, each well nested),
  `setVariableAccepted_spec` and `legitimationRefused_iff`.
- **Response IntegrityId profiles** (phase 9b). Where a keyed reply carries its
  IntegrityId is a peer fact: the emulator and a CPU 1214C share key family 01 but
  place it differently. `responseIntegrity` gives the position per peer, key family and
  function (`--emulator` selects the emulator's), and `decodeWithIntegrity_spec` says
  what the reply decoder then accepts.
- **Reply IntegrityId values** (2026-12-12). On every captured controller reply the id
  is the request's id plus the request's sequence number (`replyIntegrityId`, with the
  session activation and the S7-1200 challenge read as named exceptions), and the client
  refuses a reply that carries another. `checkReplyIntegrityId_ends`: an accepted reply
  other than EXPLORE ends with exactly that id, in its shortest form, and four zero
  bytes; `checkReplyIntegrityId_explore` places it after an EXPLORE reply's return value
  and ExploreId; `Keyed.openReplyTo_spec` ties the check to opening a keyed reply. The
  s7commplus emulator sends the same values (gijzelaerr/s7commplus#288)
  in its own places (`emulatorReplyIdFill`), so
  `integration/run.py` and `tls/integration.py` check them too.
- **Session payloads, characterised** (phase 8d). `decodeSecurityKey_canonical`: an
  accepted SecurityKey is struct 1800's header and exactly the members
  `SecurityKey.items` writes, each in an accepted form. The CreateObject reply and the
  legitimation challenge decoders are lossy (they keep a few fields and ignore what
  follows), so `decodeCreateObjectReply_canonical` and
  `decodeLegitimationChallenge_canonical` describe the payloads they accept instead of
  re-encoding them. `parseFingerprint_spec`: the fingerprint shape, with the key id
  upper-cased.
- **Key renewal** (`Client.renewSessionKey`, `Keyed.finishRenewal`): a new SecurityKey
  written with SetVariable under the old key. `Keyed.finishRenewal_spec` and
  `Keyed.finishRenewal_unopened`: the new key is installed only once the reply opens
  under the old key and accepts the write; the counters carry on. The renewal frames of
  a recorded s7commplus renewal re-encode byte for byte.
- **Frames** (`LeanS7CommPlus.Frame`). `decodeFrame_encodeFrame`: round trip.
  `decodeFrame_canonical`: every accepted frame is exactly the encoding of the
  decoded version and data.
- **Fragment reassembly** (`LeanS7CommPlus.Fragments`): replies split over several
  fragments, with the trailer after the last only. `decodeFragments_encode` and
  `reassemble_encodeFragments`: round trip, and the reassembled data is the fragments'
  data in order. `decodeFragments_canonical`: every accepted message is exactly the
  encoding of its fragments. `reassemble_bound`: at most `maxFragments` (4096)
  fragments and 65535 bytes per fragment. `reassemble_splitData`: reassembly undoes the
  emulator's split.
- **V3 frames over an abstract MAC** (`LeanS7CommPlus.Integrity`): the HMAC envelope of
  SessionKey sessions, for single frames and for fragmented responses whose tags form
  a chain (`ChainedMac`, with the independent and PLCSIM feed-forward dialects as
  instances). `openV3_sealV3` and `openFragments_sealFragments`: round trips.
  `sealV3_of_openV3` and `openFragments_sound`: an accepted frame or response is
  exactly the seal of the data it yields.
- **SHA-256 and HMAC-SHA256** (`LeanS7CommPlus.Sha256`), checked against Python's
  `hashlib` and `hmac` on 48 known-answer vectors and RFC 4231. `Mac.hmacSha256` is the
  V3 tag, and `ChainedMac.stateResume` the chaining of real S7-1200/1500 firmware.
  All three chaining dialects seal a fragmented response byte for byte as the Python
  emulator and verifier do. `stateResume_first_tag` and
  `sealFragments_stateResume_single`: the chain starts with the standard HMAC. The
  implementation is not proved equal to FIPS 180-4, and is not constant-time.
- **IntegrityIds** (`LeanS7CommPlus.IntegrityId`): separate read and write counters, as
  in the Python client. `IntegrityCounters.next_read` and `IntegrityCounters.next_write`: a request uses
  and steps only its own counter. `IntegrityCounters.ids_consecutive` and `IntegrityCounters.ids_nodup`:
  the requests of one kind get consecutive ids, none repeated within 2³² of them.
  `ReadRequest.encode_insert` and `WriteRequest.encode_insert`: the request encoders
  place the id before the four fill bytes. The response position is a named parameter
  (`ResponseIntegrity`), with round trips for the leading and trailing forms.
  `decodeLeadingIntegrityId_canonical` and `decodeTrailingIntegrityId_canonical`: the id
  in any 32-bit VLQ form, then the rest of the payload, or exactly `tail` zero bytes.

Every frame of a real CPU 1214C V4.2.2 session (`fixtures/`) decodes and
re-encodes byte for byte, and the VLQ encoders match the Python reference on
boundary values.

`integration/run.py` runs the Lean client against the Python s7commplus emulator, with
whole and with fragmented replies and in a SessionKey session, and
`integration/fuzz.py` compares the Lean decoders with the Python ones on mutated input.

[`conformance/v1/`](conformance/v1/README.md) is a corpus of 2822 decoder cases with
the Lean decoders' answers, for implementations in other languages: each one provides
a decoder oracle with the line protocol of `DecodeMain.lean`, and
`python integration/conformance.py check-oracle ORACLE` must report every case passing.
`check-python` runs s7commplus's decoders against it.

```console
lake build lean-s7commplus-cli
lake exe lean-s7commplus-cli 127.0.0.1 PORT read 1 0 4
lake exe lean-s7commplus-cli --sessionkey HOST 102 read-lids 0x8A0E005A 11
lake exe lean-s7commplus-cli --sessionkey HOST 102 type-info
lake exe lean-s7commplus-cli --sessionkey HOST 102 read-tag GT_Scratch_Opt.Counter
lake exe lean-s7commplus-cli 127.0.0.1 PORT read-multi 1:0:4 7:0:4 99:0:1
lake exe lean-s7commplus-cli --sessionkey HOST 102 read-tags GT_Scratch_Opt.Counter GT_Scratch_Opt.Total
```

`read-lids AREA LID...` reads one variable by its access area and LID path and prints its
datatype and big-endian bytes. A data block's area is `0x8A0E0000` plus its number; the
LIDs are the rest of the access sequence that s7commplus's browse() gives. This reaches the members of
an optimized data block, which refuse absolute reads.

`type-info` explores the type-information container and prints each type object's
relation id and members (LID, software datatype, offset-info selector, name).
`type-of AREA` prints the type-info id that LID 1 of an access area holds: the relation
id of the type object that describes a data block.

`read-tag BLOCK.TAG` reads a tag by name, such as `Motor.Speeds[3]` or
`Line.Stations[2].State`. It finds the data block by name, reads its type information
and turns the name into a LID path (`LeanS7CommPlus.Symbols`), then reads it as
`read-lids` does. Indices of a multi-dimensional element go in the order s7commplus's
browse() labels them, `Grid[1,0]`. `symbols` prints every tag of every data block with its access
sequence and software datatype, in the format of s7commplus's browse().

`read-multi DB:START:SIZE...`, `write-multi DB:START:HEX...`, `read-lids-multi
AREA:LID:LID...`, `write-lids-multi AREA:LID:LID=HEX...` (each value a BLOB) and
`read-tags BLOCK.TAG...` read or write several items in as few
requests as the limits allow and print one line per item, in order: the value (as `read`,
`read-lids` or `read-tag` print it) or `ok`, or `error 0xCODE` with the PLC's error for that
item. `--max-items N` and `--max-request-bytes N` change the limits; 0 turns one off.
Return values and PLC error codes print as `0x` and upper-case hex, as s7commplus prints
them (`showCode`).

`lean-s7commplus-tls-cli` (in [`tls/`](tls/README.md)) runs the same commands over TLS,
with the same output and limits: both CLIs parse and run them in `LeanS7CommPlus.Cli`,
over the operations of a `PlcSession`, which the plain and the TLS client both are. A
PLC that accepts only TLS sessions (most current S7-1500s, S7-1200 from FW V4.3)
answers this CLI's CreateObject with SERVICE_TLS_ONLY and
no session, and the error says so (`createObjectRefusal`).

`--sessionkey` before the host opens a V1 SessionKey session (families 00 and 01).
`--test-key2 HEX` does the same with a given key2 instead of a random one; it exists
for the emulator, which holds a configured session key and so must see the key2 it was
configured for.

Do not connect this software to production equipment.

## Relation to other projects

- [s7commplus](https://github.com/gijzelaerr/s7commplus): the Python
  implementation. It is the behavioural reference and the test oracle; its
  emulator is the first live target.
- [lean-s7](https://github.com/gijzelaerr/lean-s7): the same approach for classic
  S7comm (S7-300/400, and PUT/GET on S7-1200/1500). S7CommPlus is out of scope
  there.

## Licence

MIT; see [LICENSE](LICENSE). Siemens, S7, SIMATIC and TIA Portal are trademarks of
Siemens AG. This project is not affiliated with or endorsed by Siemens.
