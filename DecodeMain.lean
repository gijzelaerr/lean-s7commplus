import LeanS7CommPlus

/-!
Decoder oracle for the differential fuzzer (integration/fuzz.py). Each input line is
`KIND HEX`; each output line is `ok RESULT CONSUMED` or `err`. RESULT is the value
in the Python reference's representation:

- `u32`, `u64`, `i32`, `i64`: a VLQ, as a decimal number;
- `pvalue`: a scalar PValue, as the hex of the bytes `decode_pvalue_to_bytes` returns
  (VLQ integers re-packed to their fixed width, BLOB and WSTRING as their bytes).
- `challenge`: a GetVarSubstreamed reply payload, as the hex of the challenge
  `_parse_get_var_substreamed_response` returns; CONSUMED is always 0.
- `level`: a GetVarSubstreamed reply payload, as the protection level
  `_parse_protection_level_response` returns; CONSUMED is always 0.
- `mode`: a ServerSessionVersion, as the legitimation exchange `extract_session_version_string`
  and `decide_legitimation_mode` pick (`legacy`, `new` or `none`); never `err`.- `vartypes`: a vartype list (after its `0xAB` tag), as `LID:CRC:SDT:FLAGS:BITFLAGS` per
  element (decimal, the fields s7commplus `parse_vartype_list` reads), joined by `;`;
- `varnames`: a varname list (after its `0xAC` tag), as the hex of each name, joined by `,`.
- `notification`: a subscription notification from its opcode, as
  `ID:TICK:SEQUENCE:TIMESTAMP:COUNTER:VALUES:ERRORS` (decimal; TIMESTAMP is `-` when absent),
  VALUES as `REF=HEX` and ERRORS as `REF=STATUS`, each sorted by reference and joined by `,`,
  keeping the last of two items with the same reference, as the dictionaries of
  `parse_subscription_notification` do.
-/

open LeanS7 LeanS7CommPlus

def hexValue (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c.toLower ∧ c.toLower ≤ 'f' then some (c.toLower.toNat - 'a'.toNat + 10)
  else none

def parseHex (text : String) : Option ByteArray := do
  let rec go : List Char → Option (List UInt8)
    | [] => some []
    | high :: low :: rest => do
      let h ← hexValue high
      let l ← hexValue low
      pure (UInt8.ofNat (h * 16 + l) :: (← go rest))
    | _ => none
  pure (← go text.toList).toByteArray

def toHex (data : ByteArray) : String :=
  String.join (data.toList.map fun byte =>
    let digits := Nat.toDigits 16 byte.toNat
    String.ofList (if digits.length == 1 then '0' :: digits else digits))

/-- The bytes `decode_pvalue_to_bytes` returns for a value. -/
def pythonRaw : PValue → ByteArray
  | .null => ByteArray.empty
  | .udint value | .aid value => uint32BE value
  | .ulint value => uint64BE value
  | .dint value => uint32BE value.toUInt32
  | .lint value | .timespan value => uint64BE value.toUInt64
  | .blob _ data => data
  | .typedBlob _ _ _ data => data
  | .wstring utf8 => utf8
  | value => value.encodeBody

/-- The bytes `decode_pvalue_to_bytes` returns for a value of a read reply or notification. -/
def pythonValueRaw : Value → ByteArray
  | .scalar value => pythonRaw value
  | .array _ elements => elements

/-- `entries` with `key` set to `value`, as a Python dictionary assignment. -/
def assign {α : Type} (entries : List (UInt32 × α)) (key : UInt32) (value : α) : List (UInt32 × α) :=
  entries.filter (·.1 != key) ++ [(key, value)]

def notificationText (n : Notification) : String :=
  let (values, errors) := n.items.foldl (init := (([] : List (UInt32 × String)), ([] : List (UInt32 × String))))
    fun (values, errors) item =>
      match item with
      | .value reference v | .valueVlq reference v =>
        (assign values reference (toHex (pythonValueRaw v)), errors)
      | .error status reference => (values, assign errors reference (toString status.toNat))
  let render (entries : List (UInt32 × String)) : String :=
    ",".intercalate ((entries.mergeSort (fun a b => a.1 ≤ b.1)).map fun (r, v) => s!"{r.toNat}={v}")
  let timestamp := n.timestamp.elim "-" (fun t => toString t.toNat)
  s!"{n.subscriptionId.toNat}:{n.creditTick.toNat}:{n.sequenceNumber.toNat}:{timestamp}:" ++
    s!"{n.changeCounter.toNat}:{render values}:{render errors}"

def decodeLine (kind : String) (data : ByteArray) : String :=
  let cursor : Cursor := { data }
  let result : Except DecodeError (String × Nat) :=
    match kind with
    | "u32" => (Vlq.decodeUInt32 cursor).map fun (v, c) => (toString v.toNat, c.offset)
    | "u64" => (Vlq.decodeUInt64 cursor).map fun (v, c) => (toString v.toNat, c.offset)
    | "i32" => (Vlq.decodeInt32 cursor).map fun (v, c) => (toString v.toInt, c.offset)
    | "i64" => (Vlq.decodeInt64 cursor).map fun (v, c) => (toString v.toInt, c.offset)
    | "pvalue" => (decodePValue cursor).map fun (v, c) => (toHex (pythonRaw v), c.offset)
    | "challenge" => (decodeLegitimationChallenge data).map fun challenge => (toHex challenge, 0)
    | "level" => (decodeProtectionLevel data).map fun level => (toString level.toNat, 0)
    | "mode" =>
      .ok (((sessionVersionString data).bind decideLegitimationMode).elim "none" LegitimationMode.name, 0)
    | "vartypes" => (decodeVartypeList cursor).map fun (list, c) =>
      (";".intercalate (list.elements.map fun e =>
        s!"{e.lid.toNat}:{e.symbolCrc.toNat}:{e.softdatatype.toNat}:{e.attributeFlags.toNat}:{e.bitOffsetFlags.toNat}"),
        c.offset)
    | "varnames" => (decodeVarnameList cursor).map fun (list, c) =>
      (",".intercalate (list.names.map toHex), c.offset)
    | "notification" => (decodeNotification cursor).map fun (n, c) => (notificationText n, c.offset)
    | _ => .error (.invalidField 0 "unknown kind")
  match result with
  | .ok (value, consumed) => s!"ok {value} {consumed}"
  | .error _ => "err"

partial def loop (stdin : IO.FS.Stream) (stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return
  let parts := line.trimAsciiEnd.toString.splitOn " "
  let output := match parts with
    | [kind, hex] => match parseHex hex with
      | some data => decodeLine kind data
      | none => "err"
    | [kind] => decodeLine kind ByteArray.empty
    | _ => "err"
  stdout.putStrLn output
  loop stdin stdout

def main : IO Unit := do
  loop (← IO.getStdin) (← IO.getStdout)
