# s7commplus-lean

An exploratory Lean 4 implementation of Siemens S7CommPlus, the protocol S7-1200 and
S7-1500 controllers use for optimized and symbolic access. Its codecs and session state
machines carry machine-checked properties (round trips, exact lengths, the exact set of
bytes each decoder accepts), and a client built on them reads, writes and browses real
controllers.

**Experimental. Do not connect this software to production equipment.**

## Status

| Session kind | Emulator | Real controllers (runs of this client) |
| --- | --- | --- |
| Plain V1 | Reads, writes, browse, fragmented replies | None: every tested CPU needs a SessionKey or TLS |
| V1 SessionKey, key family 00 | Yes | CPU 1512SP F-1 PN FW V2.6.1 (browse, read, write, key renewal); CPU 1511-1 PN FW V2.9.9 without TLS; CPU 1512SP F-1 PN FW V1.8.4 (symbolic reads) |
| V1 SessionKey, key family 01 | Yes | CPU 1211C FW V4.5.2 configured as V4.2: browse, read, write, renewal, and password legitimation (right password accepted, wrong one refused) |
| TLS 1.3 ([`tls/`](tls/README.md)) | Yes | CPU 1511-1 PN FW V2.9.9 and CPU 1512SP F-1 PN FW V3.0.3: browse, read, write, a wrong certificate pin refused. Legacy legitimation on a CPU 1512SP F-1 PN FW V4.1.6 configured as V3.0 |
| PLCSIM key family 03 | Emulator only: reads, writes, browse, password legitimation; renewal refused as s7commplus refuses it | None |

Not yet met by a controller: the new TLS legitimation exchange (AES-256-CBC, with a user
name), an S7-1200 on FW V4.0, and batch limits measured on hardware.
[The completeness contract](docs/COMPLETENESS.md) lists every feature with what is
proved, tested and seen on hardware, and the gates still open.

### Client operations

Read and write data blocks at absolute offsets; read and write by access area and LID path
(which reaches the members of optimized data blocks) and by tag name; read and write many
items in as few requests as s7commplus's limits allow, with one result per item; list the
data blocks and the type information; read the CPU operating state, block properties, the
CPU identification (I&M0 to I&M3) and clock; legitimate with a password; renew the
SessionKey.

Out of scope for now (owner decisions, not unfinished work): process areas by name and a
Lean server.

## What is proved

Every theorem cited below, in [docs/PROOFS.md](docs/PROOFS.md) and in
[docs/COMPLETENESS.md](docs/COMPLETENESS.md) is checked by `lake exe
s7commplus-lean-axioms`, which also fails if any project theorem depends on an axiom
beyond `propext`, `Classical.choice` and `Quot.sound` (no `sorry`), or if a codec
appears in no theorem without being listed in [docs/COVERAGE.md](docs/COVERAGE.md).

| Area | Modules | Main theorems |
| --- | --- | --- |
| VLQ integers, 32 and 64 bits, signed and unsigned | `Vlq`, `VlqSigned`, `VlqAssurance` | Round trips (`Vlq.decodeUInt32_encodeUInt32`, `Vlq.decodeInt64_encodeInt64`), shortest encodings (`Vlq.decodeUInt32_minimal`), the exact accepted sets (`Vlq.decodeUInt32_eq_ok_iff`, `Vlq.decodeInt64_eq_ok_iff`) |
| Values and object trees | `PValue`, `Tree`, `TypeInfo` | `decodePValue_encode`, `decodePValue_canonical`, `decodeTree_encode`, `decodeTree_canonical`, `decodeVartypeList_canonical` |
| Frames, fragments, headers | `Frame`, `Fragments`, `Message` | `decodeFrame_canonical`, `decodeFragments_canonical`, `reassemble_bound`, `decodeRequestHeader_canonical` |
| Reads and writes | `Access`, `Write`, `Batch`, `Multi`, `MultiAssurance` | `decodeReadRequest_canonical`, `decodeWriteRequest_canonical`, `ReadReply.results_spec`, `planRequests_spec`, `readBatch_one_per_item`, `readBatchWith_recorded`, `writeEach_stops` |
| Notifications and subscriptions | `Notification`, `Alarm`, `Subscription` | `decodeNotification_canonical`, `decodeAlarmNotification_canonical`, `Subscription.decodeReferenceList_canonical` |
| CPU state, block properties, identification | `CpuState`, `BlockProperties`, `Identification` | `cpuState_run_iff`, `kindOfTypeInfo_global_iff`, `decodeImRecord_canonical` |
| Session state machines | `Session`, `KeyedSession` | `Session.send_spec`, `Session.receive_spec`, `Session.ready_only_after_setup`, `Session.sendKeyed_spec`, `Keyed.openReply_sound`, `Keyed.finishRenewal_spec` |
| V3 integrity and IntegrityIds | `Integrity`, `IntegrityId` | `openV3_sealV3`, `openFragments_sound`, `IntegrityCounters.ids_nodup`, `checkReplyIntegrityId_ends` |
| Legitimation | `Legitimation`, `TlsLegitimation` | `legitimationRefused_iff`, `legitimationOutcome_ok_iff`, `legitimate_omsSecret_after_response` |

**Not proved:** the cryptographic primitives (AES, PRESENT, the curve ladder, SHA-1,
SHA-256, HMAC) are checked against known-answer vectors only, and are not constant-time;
splitting a tag name's text into steps is tested, not proved (resolving the steps is); the IO code of
the clients and the CLI are not proved beyond the batch loops and the request path every
request takes (`ClientIO.exchange_sends`, `ClientIO.exchange_ok`), but read controller
bytes only through the proved decoders. Behaviour that only a controller decides (where a reply carries its
IntegrityId, fragment sizes, operating-state codes) is a named parameter with the capture
that fixes it, not a theorem.

## Testing

Besides the proofs, every change runs:

- `s7commplus-lean-tests`: unit tests, VLQ vectors from s7commplus's `vlq.py`, and
  [fixtures](fixtures/) from real controllers (every frame of a CPU 1214C V4.2.2 session
  decodes and re-encodes byte for byte);
- `integration/run.py`: the Lean client against the Python s7commplus emulator, with whole
  and fragmented replies and in a SessionKey session;
- `integration/fuzz.py`: a differential fuzzer comparing the Lean decoders with the Python
  ones on mutated input (no input may be accepted with a different value);
- [`tla/`](tla/README.md): TLA+ models of the concurrent and long-lived behaviour (the
  asyncio client, key renewal, resubscribe, the sequence wrap, the session lifecycle),
  checked by TLC. They found two bugs in s7commplus.

## Build and use

The toolchain is pinned in `lean-toolchain` and must match
[lean-s7](https://github.com/gijzelaerr/lean-s7)'s, which this package depends on.

[`conformance/v1/`](conformance/v1/README.md) is a corpus of 2822 decoder cases with
the Lean decoders' answers, for implementations in other languages: each one provides
a decoder oracle with the line protocol of `DecodeMain.lean`, and
`python integration/conformance.py check-oracle ORACLE` must report every case passing.
`check-python` runs s7commplus's decoders against it.

```console
lake build LeanS7CommPlus s7commplus-lean-tests s7commplus-lean-axioms s7commplus-lean-cli s7commplus-lean-decode
lake exe s7commplus-lean-tests
lake exe s7commplus-lean-axioms
python -m pip install "s7commplus @ git+https://github.com/gijzelaerr/s7commplus@<commit pinned in .github/workflows/ci.yml>"
python integration/run.py
python integration/fuzz.py
```

The command-line client:

```console
lake exe s7commplus-lean-cli 127.0.0.1 PORT read 1 0 4
lake exe s7commplus-lean-cli 127.0.0.1 PORT read-multi 1:0:4 7:0:4 99:0:1
lake exe s7commplus-lean-cli --sessionkey HOST 102 read-lids 0x8A0E005A 11
lake exe s7commplus-lean-cli --sessionkey HOST 102 read-tag GT_Scratch_Opt.Counter
lake exe s7commplus-lean-cli --sessionkey HOST 102 read-tags GT_Scratch_Opt.Counter GT_Scratch_Opt.Total
lake exe s7commplus-lean-cli --sessionkey HOST 102 type-info
```

Connection options, before the host:

- `--sessionkey` opens a V1 SessionKey session (key families 00 and 01);
  `--password PW` legitimates it.
- `--test-key2 HEX` uses a given key2 instead of a random one; it exists for the
  emulator, which holds a configured session key.
- `--renew` renews the SessionKey before running the command.
- `--emulator` selects the emulator's reply IntegrityId layout instead of a controller's.

Commands:

| Command | What it does |
| --- | --- |
| `read DB START SIZE`, `write DB START HEX` | Absolute data-block access (standard-access blocks only) |
| `read-lids AREA LID...` | Read one variable by access area and LID path; a data block's area is `0x8A0E0000` plus its number. Reaches optimized blocks |
| `read-tag BLOCK.TAG` | Read by name, such as `Motor.Speeds[3]` or `Grid[1,0]`, resolved through the type information |
| `read-multi DB:START:SIZE...`, `write-multi DB:START:HEX...`, `read-lids-multi AREA:LID:LID...`, `write-lids-multi AREA:LID:LID=HEX...`, `read-tags BLOCK.TAG...` | Several items in as few requests as the limits allow, one line per item: the value, `ok` or `error 0xCODE`. `--max-items N` and `--max-request-bytes N` change the limits (0 turns one off) |
| `browse` | The data blocks, by number and name |
| `program-objects` | Every object of the program, children before their parent: `RID CLASS NUMBER LANGUAGE KNOWHOW UNLINKED NAME` (`-` for an absent number or language), as s7commplus `program_objects()` lists them |
| `explore-xml RID ZLIB_DICTS_DIR` | The first zlib document (block interface, IdentES and so on) in the object's EXPLORE reply, as s7commplus `explore_xml()` finds it, or `none` |
| `symbols` | Every tag of every data block, with its access sequence and datatype, as s7commplus's browse() prints it |
| `type-info`, `type-of AREA` | The type-information objects, and the type-info id of an access area |
| `cpu-state`, `block-properties RID [ZLIB_DICTS_DIR]`, `identify`, `clock` | The CPU's operating state, a block's properties (with the preset dictionaries also its IdentES author, family, user-defined ID, version and data block kind), the I&M records and module name, the PLC clock |
| `comments ZLIB_DICTS_DIR` | The comments typed in TIA Portal on every data block member and process-area tag, one `NAME<TAB>LANGUAGE<TAB>TEXT` line each (tabs, line ends and backslashes escaped), as s7commplus `get_comments()` resolves them. The preset dictionaries are LGPL-3.0 and not shipped: pass the zlib_dicts directory of the s7commplus package |
| `subscribe COUNT AREA:LID:LID...` | Subscribe to the variables, print COUNT notifications (`REF=HEX` or `REF=error STATUS` per item) and unsubscribe. Plain and SessionKey sessions |
| `reconnect` | Close the session and open another with the same parameters, as s7commplus `reconnect()` |
| `subscribe-reconnect COUNT AREA:LID:LID...` | Subscribe, print COUNT notifications, reconnect, recreate the subscription as s7commplus `resubscribe()` does (`restored OLD NEW`), print COUNT more and unsubscribe |
| `alarms`, `subscribe-alarms COUNT` | The active alarms, one line per alarm after a count, or subscribe to alarms, print COUNT alarm notifications and unsubscribe. Plain and SessionKey sessions |
| `set-clock NS --allow-control`, `set-operating-state STOP\|RUN --allow-control` | Set the PLC clock (nanoseconds since 1970, UTC) or switch the CPU to STOP or RUN and wait until it gets there. Refused without `--allow-control` |

`s7commplus-lean-tls-cli` in [`tls/`](tls/README.md) runs the same commands over TLS 1.3,
using [tls13-lean](https://github.com/gijzelaerr/tls13-lean) (pure Lean over HACL*; needs
a C compiler, Linux). Most current S7-1500s and S7-1200s from FW V4.3 accept only TLS
sessions; the plain CLI reports their SERVICE_TLS_ONLY refusal.

## Documentation

- [docs/PROOFS.md](docs/PROOFS.md): the theorem catalogue, module by module.
- [docs/COVERAGE.md](docs/COVERAGE.md): the proof gaps and trust boundaries, checked in CI.
- [docs/COMPLETENESS.md](docs/COMPLETENESS.md): the completeness contract, a feature and
  assurance matrix and its gates.
- [docs/plans/implementation.md](docs/plans/implementation.md): the phases, their results,
  hardware evidence and the owner's decisions.
- [docs/plans/coverage.md](docs/plans/coverage.md): the plan to full coverage of the protocol and
  its implementations, with the owner's decisions.
- [docs/releases/](docs/releases/): release notes.

## Related projects

This project is one of a family of open-source Siemens S7 libraries and tools:

**Classic S7 (S7-300/400, and PUT/GET on S7-1200/1500)**

- [python-snap7](https://github.com/gijzelaerr/python-snap7): pure Python client, server emulator and tools.
- [lean-s7](https://github.com/gijzelaerr/lean-s7): Lean 4 implementation with machine-checked codec properties and a language-neutral conformance corpus.

**S7CommPlus (S7-1200/1500)**

- [s7commplus](https://github.com/gijzelaerr/s7commplus-python): Python client and server emulator (`pip install s7commplus`); the behavioural reference for the other implementations.
- [s7commplus-c](https://github.com/gijzelaerr/s7commplus-c): C11 client with a header-only C++17 wrapper.
- [s7commplus-go](https://github.com/gijzelaerr/s7commplus-go): Go client.
- [s7commplus-rust](https://github.com/gijzelaerr/s7commplus-rust): Rust client.
- [s7commplus-java](https://github.com/gijzelaerr/s7commplus-java): Java client.

**Applications and test material**

- [ha-s7](https://github.com/gijzelaerr/ha-s7): Home Assistant integration built on python-snap7 and s7commplus.
- [s7-ground-truth](https://github.com/gijzelaerr/s7-ground-truth): TIA Portal test project with expected values, for checking S7 client libraries against real PLCs.

## Licence

MIT; see [LICENSE](LICENSE). The SessionKey public-key table and key ids derive from
HarpoS7 (MIT, [LICENSE-HarpoS7](LICENSE-HarpoS7)). Siemens, S7, SIMATIC and TIA Portal are
trademarks of Siemens AG. This project is not affiliated with or endorsed by Siemens.
