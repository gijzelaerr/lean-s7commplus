# lean-s7commplus 0.2.0 readiness — 2026-12-09

Version 0.2.0 was tagged and **published on 2026-12-09**. The repository owner approves the
version, the tag and the publication; the owner asked on 2026-12-09 for new releases of all
libraries to be published, which approved version 0.2.0 and the `v0.2.0` tag on commit
`d9f9d5c`. Version 0.1.0 and its tag are untouched.

## Version

0.2.0 rather than 0.1.1, because the changes since 0.1.0 add client operations, modules
and CLI commands, not only fixes: reads by LID path (#50), the type-information decoders
and client calls (#52–#54), reads by tag name (#55), legitimation over TLS (#43), the VLQ
assurance proofs (#44) and connecting to S7-1500 FW V1.8 (#42). The signed VLQ encoders
also change their output to the shortest form (#45). The fixes (#41, #47, #48, #49, #51
and the data-block naming in #55) are listed in [the release notes](../docs/releases/0.2.0.md).

## What changed since 0.1.0

Fifteen merged changes, #41 to #55 (`git log v0.1.0..33259f6`):

| PR | Change |
|---|---|
| #41 | Legitimation answer in the layout real controllers accept |
| #42 | S7-1500 FW V1.8: bundled key when none is advertised; PValue flags `0x80` on scalars |
| #43 | Legitimation over TLS, legacy and new exchanges; AES-256-CBC (touches `tls/`) |
| #44 | `VlqAssurance`: exact lengths, minimality, exact accepted sets, reads stay in the data; no codec changed |
| #45 | Signed VLQ encoders write the shortest form (s7commplus#272); full signed minimality |
| #46 | Completeness contract; the axiom audit checks the names it cites |
| #47 | A SessionKey legitimation refused with a positive return value is refused |
| #48 | Reply IntegrityId after the body for SetVariable and GetVarSubstreamed |
| #49 | Four fill bytes checked after an S7-1500's read reply IntegrityId |
| #50 | Reads by access area and LID path; CLI `read-lids` |
| #51 | Array flags `0x90` accepted as a fixed-size array |
| #52 | `TypeInfo`: vartype and varname list decoders with their theorems |
| #53 | The object tree decoder reads the type-information lists and AttributeIdFlags |
| #54 | `Client.typeInformation`, `Client.typeInfoId`; CLI `type-info`, `type-of` |
| #55 | `Symbols`: tag names to LID paths; CLI `read-tag`, `symbols`; data-block naming fix |

The candidate change itself only sets `version = "0.2.0"` in `lakefile.toml`, adds the
release notes and this record, and points `docs/COMPLETENESS.md` and the plan's decision 5
at them. The lean-s7 pin (`v0.4.0`, commit `80893bd`), `lake-manifest.json` and
`lean-toolchain` (`leanprover/lean4:v4.37.0-rc1`) are unchanged.

## Open issues

None: `gh issue list -R gijzelaerr/lean-s7commplus` lists no open issues on 2026-12-09
(issues are enabled). The known limits are in the release notes' "Not supported yet" and
in the contract's gates: H2 is half met (the new TLS exchange has not met a controller),
H3 is mostly met, H4 is blocked on a TIA Portal capture.

## Local validation of the candidate (Windows 11, Lean 4.37.0-rc1)

Run on 2026-12-09 on the candidate working tree (base `33259f6`, `main`, plus the edits in
this change), in a fresh worktree, with Lake 5.0.0-src+0b77e12 and a Python 3.13.16
virtual environment outside the checkout. These are the required checks of
[CLAUDE.md](../CLAUDE.md), in its order:

- `lake clean` (cleans the root package only; lean-s7 stays built), then
  `lake build LeanS7CommPlus lean-s7commplus-tests lean-s7commplus-axioms lean-s7commplus-cli lean-s7commplus-decode`:
  exit 0, "Build completed successfully (124 jobs).", no warnings.
- `lake exe lean-s7commplus-tests`: exit 0, "All lean-s7commplus tests passed."
- `lake exe lean-s7commplus-axioms`: exit 0, "axiom audit: 2366 theorems checked, 169
  documented names resolved, 0 failures".
- `python -m pip install "s7commplus==0.3.0"`: exit 0 (s7commplus 0.3.0).
- `python integration/run.py`: exit 0, "integration: all checks passed", 33 `ok` lines over
  three emulator profiles (`max_response_pdu=None sessionkey=False`, `8 False`, `8 True`).
  It also prints, three times and without failing, the Python client's message
  "PLC did not report a protection level: Malformed protection level response: expected a
  scalar UDInt, got flags=0x10 datatype=0x02".
- `python integration/fuzz.py` (seed 1, the default): exit 0, 5612 inputs,
  accept-different 0 for every kind:

  | Kind | both-accept-equal | both-reject | lean-rejects | python-rejects | accept-different |
  |---|---|---|---|---|---|
  | u32 | 536 | 255 | 63 | 0 | 0 |
  | u64 | 535 | 197 | 0 | 0 | 0 |
  | i32 | 473 | 235 | 24 | 0 | 0 |
  | i64 | 424 | 186 | 0 | 0 | 0 |
  | pvalue | 580 | 429 | 333 | 0 | 0 |
  | challenge | 199 | 106 | 0 | 0 | 0 |
  | level | 65 | 179 | 0 | 0 | 0 |
  | mode | 366 | 0 | 0 | 0 | 0 |
  | vartypes | 97 | 144 | 3 | 0 | 0 |
  | varnames | 30 | 139 | 14 | 0 | 0 |

The same sequence on unmodified `33259f6` earlier the same day gave identical results.

Not run locally: the `tls/` checks (`cd tls && lake build`, `python integration.py`).
CLAUDE.md requires them for changes to `tls/`, and they need Linux; this change does not
touch `tls/`, but #43 did since 0.1.0. CI's "Optional TLS package (ubuntu-latest)" job
passed on `33259f6`
([run 48223534542](https://github.com/gijzelaerr/lean-s7commplus/actions/runs/48223534542)).
No real controller was run for this record; the hardware results in the release notes are
those recorded by #42 to #55.

## CI evidence

[CI run 48223534542](https://github.com/gijzelaerr/lean-s7commplus/actions/runs/48223534542)
on `main` at `33259f6` passed on Linux, macOS and Windows (Windows is informational) and
in the TLS job. That is evidence for the base, not for the tagged commit.

Exact-revision evidence for tag `v0.2.0` (commit `d9f9d5c`), both green:

- [CI on the merge commit of `main`](https://github.com/gijzelaerr/lean-s7commplus/actions/runs/48244755048);
- [CI on the tag](https://github.com/gijzelaerr/lean-s7commplus/actions/runs/48246147523).

The release is at <https://github.com/gijzelaerr/lean-s7commplus/releases/tag/v0.2.0>.

## Not covered

No controller-qualified profile (gates H2–H4 are not all met). The s7commplus 0.3.0
emulator cannot serve the type-information container or legitimate over TLS, so
`type-info`, `type-of`, `read-tag` and `symbols` are covered by unit tests and the
recorded hardware runs only. Tag-name resolution is tested, not proved. The pinned
toolchain is a Lean release candidate.
