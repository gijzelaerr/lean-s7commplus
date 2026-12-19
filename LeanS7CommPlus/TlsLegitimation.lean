import LeanS7CommPlus.Legitimation
import LeanS7CommPlus.Aes

/-!
# Password legitimation over TLS

A session over TLS (S7-1200 from FW V4.3, S7-1500 from FW V2.9) legitimates with a
password, or a user name and a password on a controller with user management, in one of
two exchanges. The firmware in the device string of the ServerSessionVersion picks it:

- **legacy** (S7-1500 FW V2.9 to V3.0, S7-1200 FW V4.3 to V4.6, S7-1507S from V21.9):
  the response is `SHA-1(password)` XORed with the 20-byte challenge, written as a USINT
  array to address 304 (ServerSessionResponse). It has no user name.
- **new** (S7-1500 from FW V3.1, S7-1200 from FW V4.7, the S7-1200 G2, PLCSIM Advanced):
  a struct with the legitimation type, the user name and the password (its SHA-1 hash
  without a user name) is encrypted with AES-256-CBC under `SHA-256` of the 32-byte TLS
  exporter secret for the label `EXPERIMENTAL_OMS`, with the first 16 challenge bytes as
  the IV, and written as a BLOB to address 1846 (Legitimate). The PLC rolls that secret
  to its SHA-256 after every attempt.

Both read the challenge from address 303 first, and both are verified by reading the
effective protection level again: it must have dropped. A PLC that already grants full
access (level 1 or lower) is not legitimated, nor is one when no password is given.

Ported from s7commplus `legitimation.py`, `_session_core.py` (`_plan_legitimation`,
`_legitimation_reply`, `_check_legitimation_outcome`) and `_handshake.py`
(`_parse_protection_level_response`, `_check_legitimation_response`) at commit 8c530f8.
The element ids 40400 to 40403 and the firmware thresholds are those s7commplus cites
from thomas-v2/S7CommPlusDriver (`Legitimation/Legitimation.cs`, commit dbd61e4).
`Tests.lean` checks the requests against s7commplus's recorded
`tests/fixtures/legitimation_golden.json`.
-/

namespace LeanS7CommPlus

open LeanS7

/-- The legitimation exchange a PLC's firmware expects. -/
inductive LegitimationMode where
  | legacy
  | new
  deriving Repr, BEq, DecidableEq

def LegitimationMode.name : LegitimationMode → String
  | .legacy => "legacy"
  | .new => "new"

/-- The legitimation type in the new exchange's payload: 1 for a password alone, 2 for
    a user name and a password. -/
def LegitimationMode.typeId : LegitimationMode → UInt32
  | .legacy => 1
  | .new => 2

def AttributeId.serverSessionResponse : UInt32 := 304
def AttributeId.sessionVersionPaomString : UInt32 := 319
def AttributeId.legitimationPayloadStruct : UInt32 := 40400
def AttributeId.legitimationPayloadType : UInt32 := 40401
def AttributeId.legitimationPayloadUsername : UInt32 := 40402
def AttributeId.legitimationPayloadPassword : UInt32 := 40403

/-- The exporter label and length of the secret the new exchange derives its key from
    (s7commplus `_tls.py`). -/
def omsExporterLabel : String := "EXPERIMENTAL_OMS"
def omsExporterLength : Nat := 32

/-! ## The device string -/

/-- The value of the PAOM string element at the cursor: a flags byte, the WString
    datatype `0x15`, a length and that many bytes. -/
def readPaomValue (cursor : Cursor) : Except DecodeError ByteArray := do
  let (_, cursor) ← cursor.readUInt8
  let (datatype, cursor) ← cursor.readUInt8
  if datatype ≠ 0x15 then throw (.invalidField cursor.offset s!"device string of type {datatype}")
  let (length, cursor) ← Vlq.decodeUInt32 cursor
  let (text, _) ← cursor.readBytes length.toNat
  pure text

/-- The device string when the PAOM string element (319) starts at `index`: its key,
    then a WString that is valid UTF-8. -/
def paomStringAt (raw : ByteArray) (index : Nat) : Option String :=
  if raw.extract index (index + 2) = Vlq.encodeUInt32 AttributeId.sessionVersionPaomString then
    match readPaomValue { data := raw, offset := index + 2 } with
    | .ok text => String.fromUTF8? text
    | .error _ => none
  else none

/-- The device string of a ServerSessionVersion, such as `1;6ES7 512-1CK01-0AB0;V2.9`:
    the first place where `paomStringAt` reads one, as s7commplus
    `extract_session_version_string` searches for it. -/
def sessionVersionString (raw : ByteArray) : Option String :=
  (List.range raw.size).findSome? (paomStringAt raw)

/-- Whitespace as Python's `\s` matches it in ASCII. -/
def isAsciiSpace (c : Char) : Bool :=
  c = ' ' || c = '\t' || c = '\n' || c = '\r' || c = '\x0b' || c = '\x0c' ||
    ('\x1c' ≤ c && c ≤ '\x1f')

def isAsciiDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

def digitsValue (digits : List Char) : Nat :=
  digits.foldl (fun value c => 10 * value + (c.toNat - '0'.toNat)) 0

/-- The first of three digits that start `chars`. -/
def threeDigits : List Char → Option Char
  | a :: b :: c :: _ => if isAsciiDigit a && isAsciiDigit b && isAsciiDigit c then some a else none
  | _ => none

/-- The series digit of the last model number in an order number: the first of three
    digits after a `1` or `7` and optional whitespace, taken from the last place where
    one starts (`SIM-01500` reads as model 500, `1712` as 712). -/
def modelSeries (field : List Char) : Option Char :=
  go field none
where
  go : List Char → Option Char → Option Char
    | [], found => found
    | c :: rest, found =>
      let here := if c = '1' || c = '7' then threeDigits (rest.dropWhile isAsciiSpace) else none
      go rest (here.orElse fun _ => found)

/-- The firmware number `major * 100 + minor` of a field that is exactly `V` or `S` (any
    case), one or two digits, a dot and one to four digits. -/
def firmwareNumber (field : List Char) : Option Nat :=
  match field with
  | letter :: rest =>
    if letter = 'V' || letter = 'v' || letter = 'S' || letter = 's' then
      let (major, rest) := rest.span isAsciiDigit
      match rest with
      | '.' :: minor =>
        if 1 ≤ major.length && major.length ≤ 2 && 1 ≤ minor.length && minor.length ≤ 4 &&
            minor.all isAsciiDigit then
          some (digitsValue major * 100 + digitsValue minor)
        else none
      | _ => none
    else none
  | [] => none

/-- `field` with the ASCII-letter `prefix` (upper case) removed, any case accepted. -/
def dropPrefixAnyCase : List Char → List Char → Option (List Char)
  | [], field => some field
  | p :: ps, c :: cs => if c.toUpper = p then dropPrefixAnyCase ps cs else none
  | _ :: _, [] => none

/-- A SINUMERIK ONE order number, as s7commplus `_SINUMERIK_MODEL_NUMBER` matches it:
    `6FC5`, optional whitespace, then `5` and two digits or `317`. Its PLC is an
    S7-1500. -/
def isSinumerikOne (field : List Char) : Bool :=
  match dropPrefixAnyCase "6FC5".toList field with
  | some rest =>
    match rest.dropWhile isAsciiSpace with
    | '5' :: a :: b :: _ => isAsciiDigit a && isAsciiDigit b
    | '3' :: '1' :: '7' :: _ => true
    | _ => false
  | none => false

/-- The series of a SIPLUS RAIL order number (`6AG2 214-…`), as s7commplus
    `_SIPLUS_RAIL_MODEL_NUMBER` reads it: the `2` or `5` that starts the three digits
    after `6AG2`. `modelSeries` finds none there, since no `1` or `7` comes first. -/
def siplusRailSeries (field : List Char) : Option Char :=
  match dropPrefixAnyCase "6AG2".toList (field.dropWhile isAsciiSpace) with
  | some rest =>
    match rest.dropWhile isAsciiSpace with
    | s :: a :: b :: _ =>
      if (s = '2' || s = '5') && isAsciiDigit a && isAsciiDigit b then some s else none
    | _ => none
  | none => none

/-- The series digit of an order number, as s7commplus `_parse_paom_string` picks it:
    `5` for a SINUMERIK ONE, the SIPLUS RAIL series, else `modelSeries`. -/
def orderNumberSeries (field : List Char) : Option Char :=
  if isSinumerikOne field then some '5' else (siplusRailSeries field).orElse fun _ => modelSeries field

/-- The series digit and the firmware number of a device string
    `<paom id>;<order number>;…;<firmware>`, as s7commplus `_parse_paom_string` reads it:
    the series from the second field (`orderNumberSeries`), the firmware from the last,
    and nothing from a string with a newline. Digits and whitespace are ASCII only, where
    Python's `\d` and `\s` also match other Unicode digits and spaces. -/
def parsePaom (text : String) : Option (Char × Nat) := do
  if text.toList.contains '\n' then none
  match text.splitOn ";" with
  | _ :: model :: rest@(_ :: _) =>
    let series ← orderNumberSeries model.toList
    let firmware ← firmwareNumber (← rest.getLast?).toList
    pure (series, firmware)
  | _ => none

theorem threeDigits_digit (chars : List Char) (c : Char) (h : threeDigits chars = some c) :
    isAsciiDigit c = true := by
  unfold threeDigits at h
  split at h
  · split at h
    · rename_i hd
      simp only [Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true] at hd
      exact hd.1.1
    · contradiction
  · contradiction

theorem modelSeries.go_digit : ∀ (field : List Char) (found : Option Char) (c : Char),
    (∀ d, found = some d → isAsciiDigit d = true) → modelSeries.go field found = some c →
      isAsciiDigit c = true
  | [], found, c, hfound, h => hfound c h
  | x :: rest, found, c, hfound, h => by
    simp only [modelSeries.go] at h
    refine modelSeries.go_digit rest _ c ?_ h
    intro d hd
    split at hd
    · rcases hhere : threeDigits (rest.dropWhile isAsciiSpace) with _ | e
      · rw [hhere] at hd
        exact hfound d hd
      · rw [hhere] at hd
        simp only [Option.orElse, Option.some.injEq] at hd
        subst hd
        exact threeDigits_digit _ _ hhere
    · exact hfound d hd

/-- The series `modelSeries` returns is an ASCII digit. -/
theorem modelSeries_digit (field : List Char) (c : Char) (h : modelSeries field = some c) :
    isAsciiDigit c = true :=
  modelSeries.go_digit field none c (by simp) h

theorem siplusRailSeries_digit (field : List Char) (c : Char) (h : siplusRailSeries field = some c) :
    isAsciiDigit c = true := by
  unfold siplusRailSeries at h
  split at h
  · split at h
    · split at h
      · rename_i s a b _ hcond
        simp only [Option.some.injEq] at h
        subst h
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcond
        rcases hcond.1.1 with rfl | rfl <;> decide
      · contradiction
    · contradiction
  · contradiction

/-- The series `orderNumberSeries` returns is an ASCII digit. -/
theorem orderNumberSeries_digit (field : List Char) (c : Char) (h : orderNumberSeries field = some c) :
    isAsciiDigit c = true := by
  unfold orderNumberSeries at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    decide
  · rcases hs : siplusRailSeries field with _ | d
    · rw [hs] at h
      exact modelSeries_digit field c h
    · rw [hs] at h
      simp only [Option.orElse, Option.some.injEq] at h
      subst h
      exact siplusRailSeries_digit field _ hs

/-- An accepted device string has no newline, at least three `;`-separated fields, a
    series digit read from its second field and a firmware number in its last. -/
theorem parsePaom_spec (text : String) (series : Char) (firmware : Nat)
    (h : parsePaom text = some (series, firmware)) :
    '\n' ∉ text.toList ∧ isAsciiDigit series = true ∧
      ∃ paomId model rest last, text.splitOn ";" = paomId :: model :: rest ∧ rest.getLast? = some last ∧
        orderNumberSeries model.toList = some series ∧ firmwareNumber last.toList = some firmware := by
  unfold parsePaom at h
  split at h
  · rename_i paomId model second rest hsplit
    simp only [List.contains_iff_mem, bind, pure] at h
    by_cases hnl : '\n' ∈ text.toList
    · simp [hnl] at h
    · simp only [hnl, ite_false, Option.bind_eq_some_iff,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨s, hs, last, hlast, fw, hfw, rfl, rfl⟩ := h
      exact ⟨hnl, orderNumberSeries_digit _ _ hs, paomId, model, second :: rest, last, hsplit, hlast, hs, hfw⟩
  · simp only [List.contains_iff_mem, bind] at h
    by_cases hnl : '\n' ∈ text.toList <;> simp [hnl] at h

def isAsciiLetter (c : Char) : Bool := ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z')

/-- An S7-1200 G2 order number, as s7commplus `_S7_1200_G2_ORDER_NUMBER` matches it: an
    S7-1200 number (`21x`) whose second group has a `5` in its fourth place
    (`6ES7 214-1AH50-0XB0`, `6ES7 216-1AL51-0XB0`, `6AG1 214-1AF50-2XB0`). -/
def isS71200G2 (field : List Char) : Bool :=
  match field.dropWhile isAsciiSpace with
  | '6' :: rest =>
    let afterPrefix : Option (List Char) :=
      match dropPrefixAnyCase "ES7".toList rest with
      | some r => some r
      | none =>
        match dropPrefixAnyCase "AG".toList rest with
        | some (d :: r) => if isAsciiDigit d then some r else none
        | _ => none
    match afterPrefix.map (·.dropWhile isAsciiSpace) with
    | some ('2' :: '1' :: d :: '-' :: e :: l1 :: l2 :: '5' :: f :: '-' :: _) =>
      isAsciiDigit d && isAsciiDigit e && isAsciiLetter l1 && isAsciiLetter l2 && isAsciiDigit f
    | _ => false
  | _ => false

/-- The exchange the firmware of a device string expects, `none` when it does not
    support legitimation (s7commplus `decide_legitimation_mode`). -/
def decideLegitimationMode (text : String) : Option LegitimationMode := do
  let (series, firmware) ← parsePaom text
  let g2 := match text.splitOn ";" with
    | _ :: model :: _ => isS71200G2 model.toList
    | _ => false
  if series = '5' then
    if firmware < 209 then none
    else some (if firmware < 301 then .legacy else .new)
  else if series = '2' && g2 then
    some .new
  else if series = '2' then
    if firmware < 403 then none
    else some (if firmware < 407 then .legacy else .new)
  else if series = '6' then
    if firmware < 2109 then none else some .legacy
  else none

/-! ## The responses -/

/-- The legacy response: `SHA-1(password)` XORed with the first 20 challenge bytes. -/
def legacyLegitimationResponse (password : String) (challenge : ByteArray) : ByteArray :=
  let hash := Sha1.hash password.toUTF8
  ByteArray.mk <| (List.range 20).toArray.map fun i => hash.get! i ^^^ challenge.get! i

/-- A byte string as a BLOB value with root id 0. -/
def blobValue (data : ByteArray) : ByteArray :=
  bytes #[0x00, 0x14] ++ Vlq.encodeUInt32 0 ++ Vlq.encodeUInt32 (UInt32.ofNat data.size) ++ data

/-- The plaintext of the new exchange: a struct with the legitimation type, the user
    name and the password, each a BLOB, and a terminator. Without a user name the type is
    1 and the password travels as its SHA-1 hash; with one the type is 2 and it travels
    as UTF-8. -/
def legitimationPayload (password user : String) : ByteArray :=
  let (mode, secret) : LegitimationMode × ByteArray :=
    if user.isEmpty then (.legacy, Sha1.hash password.toUTF8) else (.new, password.toUTF8)
  bytes #[0x00, 0x17] ++ uint32BE AttributeId.legitimationPayloadStruct ++
    Vlq.encodeUInt32 AttributeId.legitimationPayloadType ++ bytes #[0x00, 0x04] ++
    Vlq.encodeUInt32 mode.typeId ++
    Vlq.encodeUInt32 AttributeId.legitimationPayloadUsername ++ blobValue user.toUTF8 ++
    Vlq.encodeUInt32 AttributeId.legitimationPayloadPassword ++ blobValue secret ++ bytes #[0x00]

/-- The AES-256 key of the new exchange: SHA-256 of the OMS exporter secret. -/
def legitimationKey (omsSecret : ByteArray) : ByteArray := Sha256.hash omsSecret

/-- The new response: the padded payload under AES-256-CBC with the first 16 challenge
    bytes as the IV. -/
def newLegitimationResponse (password user : String) (challenge omsSecret : ByteArray) : ByteArray :=
  Aes.cbcEncrypt256 (legitimationKey omsSecret) (challenge.extract 0 16)
    (Aes.pkcs7Pad (legitimationPayload password user))

/-- The OMS secret after an attempt of the new exchange: the PLC rolls it to its
    SHA-256 (s7commplus `_legitimation_sent`). -/
def rollOmsSecret (omsSecret : ByteArray) : ByteArray := Sha256.hash omsSecret

/-- The response to a challenge, or why there is none (s7commplus `_legitimation_reply`).
    A new-mode challenge shorter than the 16-byte IV is refused here; s7commplus leaves
    that to its AES library. -/
def legitimationResponse (mode : LegitimationMode) (challenge : ByteArray) (password user : String)
    (omsSecret : Option ByteArray) : Except String ByteArray :=
  match mode with
  | .legacy =>
    if challenge.size ≠ 20 then .error s!"Unexpected legacy challenge length: {challenge.size}"
    else .ok (legacyLegitimationResponse password challenge)
  | .new =>
    match omsSecret with
    | none => .error ("New legitimation requires the TLS OMS exporter secret, which could not be " ++
        "derived from this TLS session.")
    | some secret =>
      if challenge.size < 16 then .error s!"Unexpected new-mode challenge length: {challenge.size}"
      else .ok (newLegitimationResponse password user challenge secret)

/-- The SetVariable that sends a response: a USINT array to address 304 (legacy), or a
    BLOB to address 1846 (new). -/
def legitimationRequest (mode : LegitimationMode) (response : ByteArray) : Request :=
  match mode with
  | .legacy => .setVariable AttributeId.serverSessionResponse
      (bytes #[0x10, 0x02] ++ Vlq.encodeUInt32 (UInt32.ofNat response.size) ++ response)
  | .new => .setVariable AttributeId.legitimate
      (bytes #[0x00, 0x14, 0x00] ++ Vlq.encodeUInt32 (UInt32.ofNat response.size) ++ response)

/-! ## The protection level -/

/-- A flags and a datatype byte that start a scalar UDInt. -/
def levelHeader (flags datatype : UInt8) : Bool := datatype == 0x04 && flags &&& 0x10 == 0

/-- The effective protection level in a GetVarSubstreamed reply: the return value, an
    optional zero marker, then a scalar UDInt (s7commplus
    `_parse_protection_level_response`). Lower is more privileged: 0 no protection, 1
    full access, 2 read access, 3 HMI access, 4 no access. -/
def decodeProtectionLevel (payload : ByteArray) : Except DecodeError UInt32 := do
  let (returnValue, cursor) ← Vlq.decodeUInt64 { data := payload }
  if returnValue ≠ 0 then
    throw (.remoteFailure 0 s!"GetVarSubstreamed for the protection level failed with return value {showCode returnValue}")
  let cursor := valueStart levelHeader cursor
  let (flags, cursor) ← cursor.readUInt8
  let (datatype, cursor) ← cursor.readUInt8
  if datatype ≠ 0x04 ∨ flags &&& 0x10 ≠ 0 then
    throw (.invalidField cursor.offset s!"expected a scalar UDInt, got flags {flags} type {datatype}")
  let (level, _) ← Vlq.decodeUInt32 cursor
  pure level

/-! ## The decisions -/

/-- Whether to legitimate, and how (s7commplus `_plan_legitimation` after its TLS
    check): an error when the level is unknown or the firmware does not support
    legitimation, `none` when the PLC grants full access or no password is given. -/
def planLegitimation (level : Option UInt32) (password : String) (serverSessionVersion : ByteArray) :
    Except String (Option LegitimationMode) :=
  match level with
  | none => .error "PLC does not report a protection level, so legitimation cannot be verified"
  | some level =>
    if level ≤ 1 then .ok none
    else if password.isEmpty then .ok none
    else match (sessionVersionString serverSessionVersion).bind decideLegitimationMode with
      | none => .error "PLC firmware version does not support legitimation"
      | some mode => .ok (some mode)

/-- How a PLC answered a legitimation response. -/
inductive LegitimationVerdict where
  | accepted
  /-- The password (or the user name) was refused. -/
  | wrongPassword (returnValue : UInt64)
  | refused (reason : String)
  deriving Repr, BEq

/-- The verdict on a legitimation reply with function `function` (s7commplus
    `_check_legitimation_response`, then `_check_set_variable_response`). -/
def legitimationVerdict (function : UInt16) (payload : ByteArray) : LegitimationVerdict :=
  if function = errorFunction then .refused "SetVariable answered with the generic error function"
  else if payload.isEmpty then .refused "SetVariable response is empty"
  else match decodeReturnValue payload with
    | .error _ => .refused "Malformed SetVariable response"
    | .ok value =>
      if credentialsRefused value then .wrongPassword value
      else if value &&& 0x8000 ≠ 0 then .refused s!"Legitimation rejected by PLC: return_value=0x{hexUpper value}"
      else .accepted

/-- A reply is accepted only when it is not the generic error, its return value decodes,
    the credentials were not refused, and the sign bit of its 16-bit code is clear. -/
theorem legitimationVerdict_accepted (function : UInt16) (payload : ByteArray)
    (h : legitimationVerdict function payload = .accepted) :
    function ≠ errorFunction ∧ ∃ value, decodeReturnValue payload = .ok value ∧
      credentialsRefused value = false ∧ value &&& 0x8000 = 0 := by
  unfold legitimationVerdict at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · rename_i hfunction _
      split at h
      · contradiction
      · rename_i value hvalue
        split at h
        · contradiction
        · rename_i hrefused
          split at h
          · contradiction
          · rename_i hsign
            exact ⟨hfunction, value, hvalue, by simpa using hrefused, by simpa using hsign⟩

/-- How a legitimation failed: the PLC refused the credentials, or something else. -/
inductive LegitimationError where
  | wrongPassword (message : String)
  | failed (message : String)
  deriving Repr, BEq

def LegitimationError.message : LegitimationError → String
  | .wrongPassword message => message
  | .failed message => message

/-- The outcome of a legitimation from the protection level before it and the one read
    after it (s7commplus `_check_legitimation_outcome`): a level that did not drop means
    the password was refused, a level no longer reported leaves the outcome unknown. -/
def legitimationOutcome (before : UInt32) (after : Option UInt32) : Except LegitimationError Unit :=
  match after with
  | none => .error (.failed
      "Legitimation outcome is unverifiable: the PLC stopped reporting its protection level")
  | some after =>
    if after ≥ before then
      .error (.wrongPassword s!"Legitimation failed, protection level unchanged at {after}: the password was refused")
    else .ok ()

/-- A legitimation succeeds exactly when the level read after it is below the one
    before. -/
theorem legitimationOutcome_ok_iff (before : UInt32) (after : Option UInt32) :
    legitimationOutcome before after = .ok () ↔ ∃ level, after = some level ∧ level < before := by
  unfold legitimationOutcome
  split
  · simp
  · rename_i level
    by_cases h : level ≥ before
    · simp only [h, ite_true, reduceCtorEq, false_iff, not_exists, not_and, Option.some.injEq]
      intro x hx
      subst hx
      exact Nat.not_lt.mpr h
    · simp only [h, ite_false, Option.some.injEq, true_iff]
      exact ⟨level, rfl, Nat.lt_of_not_le h⟩

/-- The protection level and the OMS secret a legitimation reads and changes. -/
structure LegitimationState where
  level : Option UInt32
  omsSecret : Option ByteArray

/-- The OMS secret after a response in `mode` was sent: rolled after a new-mode
    response, whatever the PLC answered, and kept after a legacy one. -/
def omsSecretAfterResponse (mode : LegitimationMode) (omsSecret : Option ByteArray) : Option ByteArray :=
  if mode = .new then omsSecret.map rollOmsSecret else omsSecret

/-- Legitimate with `password` (and `user`, for the new exchange), sending each request
    with `send`, which returns the reply's function and payload (s7commplus
    `authenticate`): plan, read the challenge from address 303, send the response, roll
    the OMS secret after a new-mode attempt, accepted or refused (the PLC rolls its key
    for both), read the protection level again and check that it dropped. Returns the state after it, which the protection-level read updates
    also when the legitimation then fails, and the exchange used, `none` when there was
    nothing to do. -/
def legitimate {m : Type → Type} [Monad m] (send : Request → m (UInt16 × ByteArray))
    (serverSessionVersion : ByteArray) (password user : String) (state : LegitimationState) :
    m (LegitimationState × Except LegitimationError (Option LegitimationMode)) := do
  match planLegitimation state.level password serverSessionVersion with
  | .error message => pure (state, .error (.failed message))
  | .ok none => pure (state, .ok none)
  | .ok (some mode) =>
    let some before := state.level | pure (state, .error (.failed "no protection level"))
    let (_, challengeReply) ← send (.getVarSubstreamed AttributeId.serverSessionRequest)
    match decodeLegitimationChallenge challengeReply with
    | .error error => pure (state, .error (.failed s!"Malformed GetVarSubStreamed response: {reprStr error}"))
    | .ok challenge =>
      match legitimationResponse mode challenge password user state.omsSecret with
      | .error message => pure (state, .error (.failed message))
      | .ok response =>
        let (function, reply) ← send (legitimationRequest mode response)
        let omsSecret := omsSecretAfterResponse mode state.omsSecret
        match legitimationVerdict function reply with
        | .wrongPassword value =>
          pure ({ state with omsSecret }, .error (.wrongPassword
            s!"Legitimation rejected by PLC (wrong password): return_value=0x{hexUpper value}"))
        | .refused reason => pure ({ state with omsSecret }, .error (.failed reason))
        | .accepted =>
          let (_, levelReply) ← send (.getVarSubstreamed AttributeId.effectiveProtectionLevel)
          let level := (decodeProtectionLevel levelReply).toOption
          let state := { level, omsSecret }
          match legitimationOutcome before level with
          | .error error => pure (state, .error error)
          | .ok () => pure (state, .ok (some mode))

/-- Once the response to a challenge was sent, the OMS secret `legitimate` returns is
    rolled for a new-mode attempt and kept for a legacy one, whatever the PLC answered:
    accepted, refused as a wrong password, or refused otherwise. The PLC rolls its key
    for every answer, so a later attempt on the same session uses the same key as the
    PLC (the wrong-then-right password case, s7commplus-python #308). -/
theorem legitimate_omsSecret_after_response (send : Request → Id (UInt16 × ByteArray))
    (serverSessionVersion : ByteArray) (password user : String) (state : LegitimationState)
    (mode : LegitimationMode) (before : UInt32) (challenge response : ByteArray)
    (hplan : planLegitimation state.level password serverSessionVersion = .ok (some mode))
    (hlevel : state.level = some before)
    (hchallenge : decodeLegitimationChallenge (send (.getVarSubstreamed AttributeId.serverSessionRequest)).2
      = .ok challenge)
    (hresponse : legitimationResponse mode challenge password user state.omsSecret = .ok response) :
    (legitimate send serverSessionVersion password user state).1.omsSecret
      = omsSecretAfterResponse mode state.omsSecret := by
  unfold legitimate
  rw [hplan]
  simp only [hlevel]
  have id_bind : ∀ {α β : Type} (x : Id α) (f : α → Id β), x >>= f = f x := fun _ _ => rfl
  simp only [id_bind, hchallenge, hresponse]
  split <;> (try split) <;> rfl

/-! ## What the decoders accept

`readPaomValue` and `decodeProtectionLevel` are lossy: the first ignores the flags byte,
the second the marker and what follows the level. Their theorems characterise the bytes
they accept. `sessionVersionString` is a search: what it returns was read by
`paomStringAt` at some offset, right after the key of element 319. -/

/-- A device string found at `index` follows the key of element 319 there and is the
    UTF-8 text of the value `readPaomValue` read after it. -/
theorem paomStringAt_spec (raw : ByteArray) (index : Nat) (text : String)
    (h : paomStringAt raw index = some text) :
    raw.extract index (index + 2) = Vlq.encodeUInt32 AttributeId.sessionVersionPaomString ∧
      ∃ value, readPaomValue { data := raw, offset := index + 2 } = .ok value ∧
        String.fromUTF8? value = some text := by
  unfold paomStringAt at h
  split at h
  · rename_i hkey
    split at h
    · rename_i value hvalue
      exact ⟨hkey, value, hvalue, h⟩
    · contradiction
  · contradiction

/-- The device string of a ServerSessionVersion is one `paomStringAt` reads at an offset
    inside it. -/
theorem sessionVersionString_spec (raw : ByteArray) (text : String)
    (h : sessionVersionString raw = some text) :
    ∃ index, index < raw.size ∧ paomStringAt raw index = some text := by
  unfold sessionVersionString at h
  obtain ⟨index, hmem, hfound⟩ := List.exists_of_findSome?_eq_some h
  exact ⟨index, List.mem_range.mp hmem, hfound⟩

/-- An accepted device-string value is a flags byte, the WString datatype, a length in
    any 32-bit VLQ form and exactly that many bytes. -/
theorem readPaomValue_canonical (cursor : Cursor) (text : ByteArray)
    (h : readPaomValue cursor = .ok text) :
    ∃ stop flags lengthBytes, cursor.offset ≤ stop ∧
      cursor.data.extract cursor.offset stop = bytes #[flags, 0x15] ++ lengthBytes ++ text ∧
      Vlq.UInt32Form (UInt32.ofNat text.size) lengthBytes ∧ text.size < 2 ^ 32 := by
  simp only [readPaomValue, bind, Except.bind] at h
  split at h
  · contradiction
  · rename_i _ r1 h1
    obtain ⟨-, hx1, hn1⟩ := readUInt8_extract _ _ _ h1
    split at h
    · contradiction
    · rename_i _ r2 h2
      rw [hn1] at h2
      obtain ⟨-, hx2, hn2⟩ := readUInt8_extract _ _ _ h2
      simp only at hx2 hn2
      rcases ite_eq_cases h with ⟨-, h⟩ | ⟨htype, h⟩
      · simp [throw, throwThe, MonadExceptOf.throw] at h
      · have htype : r2.fst = 0x15 := by simpa using htype
        split at h
        · contradiction
        · rename_i _ r3 h3
          split at h
          · contradiction
          · rename_i _ r4 h4
            simp only [pure, Except.pure, Except.ok.injEq] at h
            subst h
            obtain ⟨stop, hstop, lengthBytes, htail, hlen, hsize⟩ :=
              challengeTail_spec _ _ _ _ _ h3 h4
            rw [hn2] at htail hstop
            simp only at htail hstop
            refine ⟨stop, r1.fst, lengthBytes, by omega, ?_, hlen, hsize⟩
            rw [← htype, bytes_pair, hx1, hx2, ByteArray.append_assoc, ← htail,
              ByteArray.extract_append_extract_of_le _ (by omega) (by omega),
              ByteArray.extract_append_extract_of_le _ (by omega) hstop]

/-- An accepted protection-level payload starts with a zero return value in any 64-bit
    VLQ form, an optional zero marker, a flags byte without bit `0x10`, the UDInt
    datatype `0x04`, and the level in any 32-bit VLQ form. Whatever follows is not
    read. -/
theorem decodeProtectionLevel_canonical (payload : ByteArray) (level : UInt32)
    (h : decodeProtectionLevel payload = .ok level) :
    ∃ consumed returnBytes marker flags levelBytes,
      payload.extract 0 consumed = returnBytes ++ marker ++ bytes #[flags, 0x04] ++ levelBytes ∧
      Vlq.UInt64Form 0 returnBytes ∧ (marker = ByteArray.empty ∨ marker = bytes #[0x00]) ∧
      flags &&& 0x10 = 0 ∧ Vlq.UInt32Form level levelBytes := by
  simp only [decodeProtectionLevel, bind, Except.bind] at h
  split at h
  · contradiction
  · rename_i _ r1 h1
    obtain ⟨hd1, hle1, hf1⟩ := Vlq.decodeUInt64_form _ _ _ h1
    simp only at hd1 hle1 hf1
    rcases ite_eq_cases h with ⟨-, h⟩ | ⟨hzero, h⟩
    · simp [throw, throwThe, MonadExceptOf.throw] at h
    · have hzero : r1.fst = 0 := by simpa using hzero
      rw [hzero] at hf1
      obtain ⟨hds, hstart⟩ := valueStart_spec levelHeader r1.snd
      rw [hd1] at hds hstart
      have hmarker : payload.extract r1.snd.offset (valueStart levelHeader r1.snd).offset =
            ByteArray.empty ∨
          payload.extract r1.snd.offset (valueStart levelHeader r1.snd).offset = bytes #[0x00] := by
        rcases hstart with hsame | ⟨hnext, hzeroByte⟩
        · exact Or.inl (by rw [hsame]; exact extract_self _ _)
        · exact Or.inr (by rw [hnext]; exact hzeroByte)
      have hstartle : r1.snd.offset ≤ (valueStart levelHeader r1.snd).offset := by
        rcases hstart with hsame | ⟨hnext, -⟩ <;> omega
      split at h
      · contradiction
      · rename_i _ r2 h2
        obtain ⟨-, hx2, hn2⟩ := readUInt8_extract _ _ _ h2
        rw [hds] at hx2
        split at h
        · contradiction
        · rename_i _ r3 h3
          rw [hn2] at h3
          obtain ⟨-, hx3, hn3⟩ := readUInt8_extract _ _ _ h3
          simp only at hx3 hn3
          rw [hds] at hx3 hn3
          have hheader : bytes #[r2.fst, r3.fst] =
              payload.extract (valueStart levelHeader r1.snd).offset
                ((valueStart levelHeader r1.snd).offset + 1 + 1) := by
            rw [bytes_pair, hx2, hx3,
              ByteArray.extract_append_extract_of_le _ (by omega) (by omega)]
          rcases ite_eq_cases h with ⟨-, h⟩ | ⟨hok, h⟩
          · simp [throw, throwThe, MonadExceptOf.throw] at h
          · have hdatatype : r3.fst = 0x04 := Decidable.byContradiction fun hne => hok (Or.inl hne)
            have hflags : r2.fst &&& 0x10 = 0 := Decidable.byContradiction fun hne => hok (Or.inr hne)
            split at h
            · contradiction
            · rename_i _ r4 h4
              simp only [pure, Except.pure, Except.ok.injEq] at h
              subst h
              rw [hn3] at h4
              obtain ⟨hd4, hle4, hf4⟩ := Vlq.decodeUInt32_form _ _ _ h4
              simp only at hd4 hle4 hf4
              refine ⟨r4.snd.offset, _, _, r2.fst, _, ?_, hf1, hmarker, hflags, hf4⟩
              rw [← hdatatype, hheader,
                ByteArray.extract_append_extract_of_le _ hle1 hstartle,
                ByteArray.extract_append_extract_of_le _ (by omega) (by omega),
                ByteArray.extract_append_extract_of_le _ (by omega) hle4]

end LeanS7CommPlus
