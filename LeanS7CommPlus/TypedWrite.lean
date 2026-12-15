import LeanS7.Binary
import LeanS7CommPlus.PValue
import LeanS7CommPlus.Tree
import LeanS7CommPlus.Reads

/-!
# Typed tag writes

s7commplus `write_tags` takes each tag's raw big-endian bytes, in the layout `read_tags`
returns, and sends them as the PValue type of the tag's software datatype
(`catalog._write_type`): the scalar type of `_WIRE_TYPES`, except for the four types of
`_WRITE_FORMS`. A CHAR goes out as a USINT; a STRING, a WSTRING and a DATE_AND_TIME as
USINT, UINT and USINT arrays of their bytes. s7commplus records that an S7-1500 (CPU
1512SP-1 PN FW V2.9, TLS) and PLCSIM Advanced V8 accept these forms and refuse the scalar
ones (catalog.py, `_WRITE_FORMS`); controller behaviour, not a theorem.

`writeForm` is that table and `typedValue` builds the value from the raw bytes as
s7commplus `encode_pvalue_typed` and `encode_pvalue_array` do. `integration/fuzz.py`
compares the encoded values with s7commplus byte for byte for every software datatype.
-/

namespace LeanS7CommPlus

open LeanS7

/-- How a tag is written: a scalar of a PValue datatype, or an array of one. -/
inductive WriteForm where
  | scalar (datatype : UInt8)
  | array (element : UInt8)
  deriving BEq, DecidableEq, Repr

/-- The scalar PValue datatype of a software datatype (s7commplus `catalog._WIRE_TYPES`). -/
def wireType (softdatatype : UInt8) : Option UInt8 :=
  match softdatatype with
  | 1 | 40 => some DataType.bool
  | 2 | 3 | 200 => some DataType.byte
  | 4 | 12 | 144 | 145 | 146 | 147 | 148 | 149 | 150 | 151 | 152 | 153 | 154 | 155 | 156 | 168 | 169 | 170 => some DataType.word
  | 5 | 160 | 161 | 162 | 163 | 164 | 192 | 193 | 195 | 196 | 197 => some DataType.int
  | 6 | 128 | 129 | 130 | 134 | 171 => some DataType.dword
  | 7 | 11 => some DataType.dint
  | 8 => some DataType.real
  | 9 | 53 | 61 | 173 | 174 | 175 | 208 | 209 | 210 => some DataType.uint
  | 10 | 54 | 201 => some DataType.udint
  | 14 | 66 => some DataType.timestamp
  | 19 => some 0x19  -- S7STRING, never sent: STRING has a write form
  | 48 => some DataType.lreal
  | 49 | 65 => some DataType.ulint
  | 50 => some DataType.lint
  | 51 => some DataType.lword
  | 52 => some DataType.usint
  | 55 => some DataType.sint
  | 62 => some DataType.wstring
  | 64 => some DataType.timespan
  | _ => none

/-- The form s7commplus `write_tags` sends a tag of a software datatype in
    (`catalog._write_type`), or `none` when it has none and nothing is sent. -/
def writeForm (softdatatype : UInt8) : Option WriteForm :=
  match softdatatype with
  | 3 => some (.scalar DataType.usint)
  | 19 | 14 => some (.array DataType.usint)
  | 62 => some (.array DataType.uint)
  | other => (wireType other).map .scalar

/-- Read one value that covers all of `data`. -/
def readExactly {α : Type} (read : Cursor → Except DecodeError (α × Cursor)) (data : ByteArray) :
    Except DecodeError α := do
  let (value, rest) ← read { data }
  rest.finish
  pure value

/-- The scalar PValue of `datatype` whose big-endian bytes are `data`
    (s7commplus `encode_pvalue_typed` for the types a write form names). -/
def typedScalar (datatype : UInt8) (data : ByteArray) : Except DecodeError PValue :=
  match datatype with
  | 0x01 => .bool <$> readExactly Cursor.readUInt8 data  -- BOOL
  | 0x02 => .usint <$> readExactly Cursor.readUInt8 data  -- USINT
  | 0x0a => .byte <$> readExactly Cursor.readUInt8 data  -- BYTE
  | 0x06 => .sint <$> readExactly Cursor.readUInt8 data  -- SINT
  | 0x03 => .uint <$> readExactly Cursor.readUInt16BE data  -- UINT
  | 0x0b => .word <$> readExactly Cursor.readUInt16BE data  -- WORD
  | 0x07 => .int <$> readExactly Cursor.readUInt16BE data  -- INT
  | 0x04 => .udint <$> readExactly Cursor.readUInt32BE data  -- UDINT
  | 0x0c => .dword <$> readExactly Cursor.readUInt32BE data  -- DWORD
  | 0x08 => (.dint ·.toInt32) <$> readExactly Cursor.readUInt32BE data  -- DINT
  | 0x0e => .real <$> readExactly Cursor.readUInt32BE data  -- REAL
  | 0x05 => .ulint <$> readExactly Cursor.readUInt64BE data  -- ULINT
  | 0x0d => .lword <$> readExactly Cursor.readUInt64BE data  -- LWORD
  | 0x09 => (.lint ·.toInt64) <$> readExactly Cursor.readUInt64BE data  -- LINT
  | 0x0f => .lreal <$> readExactly Cursor.readUInt64BE data  -- LREAL
  | 0x10 => .timestamp <$> readExactly Cursor.readUInt64BE data  -- TIMESTAMP
  | 0x11 => (.timespan ·.toInt64) <$> readExactly Cursor.readUInt64BE data  -- TIMESPAN
  | _ => .error (.invalidField 0 s!"PValue datatype {datatype} is not written from raw bytes")

/-- The value `write_tags` sends for a tag's raw bytes in a write form. An array's bytes
    must be whole elements. -/
def typedValue : WriteForm → ByteArray → Except DecodeError Value
  | .scalar datatype, data => .scalar <$> typedScalar datatype data
  | .array element, data =>
    if arrayElementSize element ≠ 0 ∧ data.size % arrayElementSize element = 0 then
      .ok (.array element data)
    else .error (.invalidField 0 s!"{data.size} bytes are not whole elements of datatype {element}")

/-! ## What the table and the builder guarantee -/

theorem writeForm_char : writeForm 3 = some (.scalar DataType.usint) := rfl
theorem writeForm_string : writeForm 19 = some (.array DataType.usint) := rfl
theorem writeForm_wstring : writeForm 62 = some (.array DataType.uint) := rfl
theorem writeForm_dateAndTime : writeForm 14 = some (.array DataType.usint) := rfl

/-- Whether a form is one `typedValue` can build for some bytes: a scalar of a datatype
    `typedScalar` reads, or an array of an element type with a fixed size. -/
def WriteForm.supported : Option WriteForm → Bool
  | some (.scalar datatype) =>
    [DataType.bool, DataType.usint, DataType.byte, DataType.sint, DataType.uint, DataType.word,
      DataType.int, DataType.udint, DataType.dword, DataType.dint, DataType.real, DataType.ulint,
      DataType.lword, DataType.lint, DataType.lreal, DataType.timestamp, DataType.timespan].contains datatype
  | some (.array element) => arrayElementSize element != 0
  | none => true

theorem writeForm_supported_all :
    (List.range 256).all (fun n => WriteForm.supported (writeForm (UInt8.ofNat n))) = true := by
  decide +kernel

/-- No software datatype with a write form fails for its datatype alone. -/
theorem writeForm_supported (softdatatype : UInt8) : WriteForm.supported (writeForm softdatatype) = true := by
  have h := List.all_eq_true.mp writeForm_supported_all softdatatype.toNat
    (List.mem_range.mpr softdatatype.toNat_lt)
  simpa [UInt8.ofNat_toNat] using h

theorem readExactly_extract {α : Type} (read : Cursor → Except DecodeError (α × Cursor)) (data : ByteArray)
    (value : α) (h : readExactly read data = .ok value) :
    ∃ rest, read { data } = .ok (value, rest) ∧ rest.offset = rest.data.size := by
  simp only [readExactly, bind, Except.bind, pure, Except.pure] at h
  split at h
  · contradiction
  · rename_i result hread
    split at h
    · contradiction
    · rename_i hfinish
      injection h with h
      subst h
      exact ⟨result.2, hread, Cursor.finish_ok _ hfinish⟩

theorem readExactly_uint8 (data : ByteArray) (value : UInt8)
    (h : readExactly Cursor.readUInt8 data = .ok value) : bytes #[value] = data := by
  obtain ⟨rest, hread, hend⟩ := readExactly_extract _ _ _ h
  obtain ⟨_, hv, hn⟩ := readUInt8_extract _ _ _ hread
  subst hn
  simp only at hend hv
  rw [hv, hend, ByteArray.extract_zero_size]

theorem readExactly_uint16 (data : ByteArray) (value : UInt16)
    (h : readExactly Cursor.readUInt16BE data = .ok value) : uint16BE value = data := by
  obtain ⟨rest, hread, hend⟩ := readExactly_extract _ _ _ h
  obtain ⟨_, hv, hn⟩ := readUInt16BE_extract _ _ _ hread
  subst hn
  simp only at hend hv
  rw [hv, hend, ByteArray.extract_zero_size]

theorem readExactly_uint32 (data : ByteArray) (value : UInt32)
    (h : readExactly Cursor.readUInt32BE data = .ok value) : uint32BE value = data := by
  obtain ⟨rest, hread, hend⟩ := readExactly_extract _ _ _ h
  obtain ⟨_, hv, hn⟩ := readUInt32BE_value _ _ _ hread
  subst hn
  simp only at hend hv
  rw [hv, hend, ByteArray.extract_zero_size]

theorem readExactly_uint64 (data : ByteArray) (value : UInt64)
    (h : readExactly Cursor.readUInt64BE data = .ok value) : uint64BE value = data := by
  obtain ⟨rest, hread, hend⟩ := readExactly_extract _ _ _ h
  obtain ⟨_, hv, hn⟩ := readUInt64BE_value _ _ _ hread
  subst hn
  simp only at hend hv
  rw [hv, hend, ByteArray.extract_zero_size]

theorem map_eq_ok {α β ε : Type} (f : α → β) (r : Except ε α) (value : β) (h : f <$> r = .ok value) :
    ∃ a, r = .ok a ∧ value = f a := by
  cases r with
  | error e => contradiction
  | ok a =>
    injection h with h
    exact ⟨a, rfl, h.symm⟩

/-- A built scalar carries the requested datatype, and its raw bytes, as `read_tags`
    returns them, are exactly the bytes written. -/
theorem typedScalar_spec (datatype : UInt8) (data : ByteArray) (value : PValue)
    (h : typedScalar datatype data = .ok value) :
    value.datatype = datatype ∧ value.rawBytes = data := by
  unfold typedScalar at h
  split at h
  all_goals first
    | contradiction
    | (subst_vars
       obtain ⟨a, hr, rfl⟩ := map_eq_ok _ _ _ h
       refine ⟨rfl, ?_⟩
       first
         | exact readExactly_uint8 _ _ hr
         | exact readExactly_uint16 _ _ hr
         | (simp only [PValue.rawBytes, UInt32.toUInt32_toInt32]; exact readExactly_uint32 _ _ hr)
         | (simp only [PValue.rawBytes, UInt64.toUInt64_toInt64]; exact readExactly_uint64 _ _ hr)
         | exact readExactly_uint32 _ _ hr
         | exact readExactly_uint64 _ _ hr)

/-- A built value has the form's datatype and gives back the written bytes. -/
theorem typedValue_spec (form : WriteForm) (data : ByteArray) (value : Value)
    (h : typedValue form data = .ok value) :
    value.datatype = (match form with | .scalar datatype => datatype | .array element => element) ∧
      value.rawBytes = data := by
  cases form with
  | scalar datatype =>
    simp only [typedValue] at h
    cases hs : typedScalar datatype data <;> simp only [hs, Functor.map, Except.map] at h
    · contradiction
    · injection h with h
      subst h
      exact typedScalar_spec _ _ _ hs
  | array element =>
    simp only [typedValue] at h
    split at h
    · injection h with h
      subst h
      exact ⟨rfl, rfl⟩
    · contradiction

end LeanS7CommPlus
