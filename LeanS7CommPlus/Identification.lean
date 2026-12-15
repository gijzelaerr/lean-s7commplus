import LeanS7CommPlus.Legitimation

/-!
# CPU identification and clock

What s7commplus `identification.py` reads from a CPU: its PROFINET identification and
maintenance (I&M) records, GetVarSubstreamed from object 49 at addresses I&M0 to I&M3,
and the PLC clock, a Timestamp on theCPUcommon (50).

An I&M record (IEC 61158-6-10) is a block header (BlockType, BlockLength, BlockVersion,
each a big-endian word) and fixed-width fields:

- I&M0 (block type 0x0020): VendorID (2), OrderID (20), IM_Serial_Number (16),
  IM_Hardware_Revision (2), IM_Software_Revision (4: a prefix `V`, `R`, `P`, `U` or `T`
  and three numbers) and five words (10) s7commplus does not read;
- I&M1 (0x0021): IM_Tag_Function (32) and IM_Tag_Location (22);
- I&M2 (0x0022): IM_Date (16);
- I&M3 (0x0023): IM_Descriptor (54).

The reference checks the block type and that the record is long enough, and reads the
fields at their offsets; it ignores BlockLength, BlockVersion and any bytes after the
fields, and so does `decodeImRecord`. `decodeImRecord_encode` and
`decodeImRecord_canonical`: a record is exactly its header and fields, of the widths its
block type gives (`ImRecord.Form`). The text fields are kept as bytes here; s7commplus
decodes them as ASCII and strips spaces and zero bytes.

The value of a GetVarSubstreamed reply (`decodeVariableReply`) follows the return value,
with an optional zero byte before it (`valueStart`, as for the legitimation challenge);
the reference reads a BLOB (an I&M record), a WString (the module name) or a Timestamp
(the clock) there.

Source: TIA Portal V21 captures of a CPU 1211C FW V4.5.2 and a CPU 1512SP F-1 PN FW V1.8.4
(2026-12-01), s7commplus `tests/test_identification.py`.
-/

namespace LeanS7CommPlus

open LeanS7

/-- The I&M data object and the addresses of its records (s7commplus
    `Ids.NATIVE_THE_IM_DATA_RID`, `Ids.IM0_DATA` to `Ids.IM3_DATA`). -/
def imDataObject : UInt32 := 49
def im0Address : UInt32 := 3753
def im1Address : UInt32 := 4063
def im2Address : UInt32 := 4064
def im3Address : UInt32 := 4065

/-- theCPUcommon, its module name (a WString) and its clock (a Timestamp) (s7commplus
    `Ids.NATIVE_THE_CPU_COMMON_RID`, `Ids.OBJECT_VARIABLE_TYPE_NAME`, `Ids.CPU_COMMON_TIME`). -/
def cpuCommonObject : UInt32 := 50
def moduleNameAddress : UInt32 := 233
def clockAddress : UInt32 := 2421

/-- The block types of I&M0 to I&M3. -/
def im0BlockType : UInt16 := 0x0020
def im1BlockType : UInt16 := 0x0021
def im2BlockType : UInt16 := 0x0022
def im3BlockType : UInt16 := 0x0023

/-- The field widths after the header. -/
def im0Widths : List Nat := [2, 20, 16, 2, 4, 10]
def im1Widths : List Nat := [32, 22]
def im2Widths : List Nat := [16]
def im3Widths : List Nat := [54]

structure ImRecord where
  blockLength : UInt16
  blockVersion : UInt16
  fields : List ByteArray

def encodeFields : List ByteArray → ByteArray
  | [] => ByteArray.empty
  | field :: rest => field ++ encodeFields rest

def ImRecord.encode (blockType : UInt16) (r : ImRecord) : ByteArray :=
  uint16BE blockType ++ (uint16BE r.blockLength ++ (uint16BE r.blockVersion ++ encodeFields r.fields))

/-- Each field has its width. -/
def FieldsFit : List Nat → List ByteArray → Prop
  | [], [] => True
  | width :: widths, field :: fields => field.size = width ∧ FieldsFit widths fields
  | _, _ => False

def decodeFields : List Nat → Cursor → Except DecodeError (List ByteArray × Cursor)
  | [], cursor => .ok ([], cursor)
  | width :: widths, cursor => do
    let (field, cursor) ← cursor.readBytes width
    let (fields, cursor) ← decodeFields widths cursor
    pure (field :: fields, cursor)

def decodeImRecord (blockType : UInt16) (widths : List Nat) (cursor : Cursor) :
    Except DecodeError (ImRecord × Cursor) := do
  let start := cursor.offset
  let (found, cursor) ← cursor.readUInt16BE
  if found ≠ blockType then
    throw (.invalidField start s!"expected I&M block type {blockType.toNat}, got {found.toNat}")
  let (blockLength, cursor) ← cursor.readUInt16BE
  let (blockVersion, cursor) ← cursor.readUInt16BE
  let (fields, cursor) ← decodeFields widths cursor
  pure ({ blockLength, blockVersion, fields }, cursor)

/-! ## I&M0 -/

/-- What s7commplus `parse_im0` reports: the order and serial numbers (bytes), the
    hardware revision and the firmware version. -/
structure Im0 where
  orderNumber : ByteArray
  serialNumber : ByteArray
  hardwareRevision : UInt16
  firmwarePrefix : UInt8
  firmware : UInt8 × UInt8 × UInt8

/-- The prefixes of IM_Software_Revision PROFINET allows: V, R, P, U and T. -/
def firmwarePrefixes : List UInt8 := [0x56, 0x52, 0x50, 0x55, 0x54]

/-- The fields of an I&M0 record as `parse_im0` reads them, or an error for a firmware
    prefix PROFINET does not allow. -/
def im0OfFields : List ByteArray → Except DecodeError Im0
  | [_, orderNumber, serialNumber, hardware, software, _] =>
    match (Cursor.readUInt16BE { data := hardware }), software.data.toList with
    | .ok (hardwareRevision, _), [first, major, minor, patch] =>
      if first ∈ firmwarePrefixes then
        .ok { orderNumber, serialNumber, hardwareRevision, firmwarePrefix := first,
              firmware := (major, minor, patch) }
      else .error (.invalidField 46 s!"unknown firmware revision prefix {first.toNat}")
    | _, _ => .error (.invalidField 0 "I&M0 fields")
  | _ => .error (.invalidField 0 "I&M0 fields")

/-- An I&M0 record (the BLOB's data). Bytes after its fields are ignored, as in the reference. -/
def decodeIm0 (record : ByteArray) : Except DecodeError Im0 := do
  let (r, _) ← decodeImRecord im0BlockType im0Widths { data := record }
  im0OfFields r.fields

/-- The text fields of an I&M1, I&M2 or I&M3 record. -/
def decodeImText (blockType : UInt16) (widths : List Nat) (record : ByteArray) :
    Except DecodeError (List ByteArray) := do
  let (r, _) ← decodeImRecord blockType widths { data := record }
  pure r.fields

/-- What `PlcSession.readIdentification` reads; a field is `none` when the controller
    refused its read. The I&M1 to I&M3 fields are raw, as the records carry them. -/
structure Identification where
  im0 : Option Im0
  im1 : Option (List ByteArray)
  im2 : Option (List ByteArray)
  im3 : Option (List ByteArray)
  moduleName : Option String

/-! ## GetVarSubstreamed replies -/

/-- The datatypes the identification and clock replies carry. -/
def variableHeader (flags datatype : UInt8) : Bool :=
  flags == 0 && (datatype == DataType.blob || datatype == DataType.wstring || datatype == DataType.timestamp)

/-- The value of a GetVarSubstreamed reply, as its datatype and the bytes s7commplus
    `parse_variable_reply` returns: a BLOB's data, a WString's UTF-8 bytes, a Timestamp's
    eight bytes. -/
def decodeVariableReply (payload : ByteArray) : Except DecodeError (UInt8 × ByteArray) := do
  let (returnValue, cursor) ← Vlq.decodeUInt64 { data := payload }
  if returnValue ≠ 0 then
    throw (.remoteFailure 0 s!"GetVarSubstreamed failed with return value {showCode returnValue}")
  let (value, _) ← decodePValue (valueStart variableHeader cursor)
  pure (value.datatype, value.rawBytes)

/-- The PLC clock in nanoseconds since 1970-01-01 UTC, from its GetVarSubstreamed reply. -/
def decodeClockReply (payload : ByteArray) : Except DecodeError UInt64 := do
  let (returnValue, cursor) ← Vlq.decodeUInt64 { data := payload }
  if returnValue ≠ 0 then
    throw (.remoteFailure 0 s!"GetVarSubstreamed failed with return value {showCode returnValue}")
  match ← decodePValue (valueStart variableHeader cursor) with
  | (.timestamp nanoseconds, _) => pure nanoseconds
  | _ => throw (.invalidField 0 "expected the PLC time as a Timestamp")

/-! ## Round trip -/

theorem encodeFields_size_of_fit : ∀ (widths : List Nat) (fields : List ByteArray),
    FieldsFit widths fields → (encodeFields fields).size = widths.sum
  | [], [], _ => rfl
  | width :: widths, field :: fields, ⟨hsize, hrest⟩ => by
    simp [encodeFields, ByteArray.size_append, hsize, encodeFields_size_of_fit widths fields hrest]

theorem decodeFields_encode : ∀ (widths : List Nat) (fields : List ByteArray) (pre suffix : ByteArray),
    FieldsFit widths fields →
    decodeFields widths { data := pre ++ (encodeFields fields ++ suffix), offset := pre.size } =
      .ok (fields, { data := pre ++ (encodeFields fields ++ suffix),
                     offset := pre.size + (encodeFields fields).size })
  | [], [], pre, suffix, _ => by simp [decodeFields, encodeFields]
  | width :: widths, field :: fields, pre, suffix, ⟨hsize, hrest⟩ => by
    subst hsize
    have r1 := Cursor.readBytes_append pre field (encodeFields fields ++ suffix)
    have r2 := decodeFields_encode widths fields (pre ++ field) suffix hrest
    simp only [ByteArray.size_append, ByteArray.append_assoc] at r2
    simp only [decodeFields, encodeFields, ByteArray.append_assoc, bind, Except.bind]
    rw [r1]
    simp only
    rw [r2]
    simp [pure, Except.pure, ByteArray.size_append, Nat.add_assoc]

/-- A record of fields of the right widths reads back, whatever surrounds it. -/
theorem decodeImRecord_encode (blockType : UInt16) (widths : List Nat) (r : ImRecord)
    (pre suffix : ByteArray) (hfit : FieldsFit widths r.fields) :
    decodeImRecord blockType widths { data := pre ++ (r.encode blockType ++ suffix), offset := pre.size } =
      .ok (r, { data := pre ++ (r.encode blockType ++ suffix),
                offset := pre.size + (r.encode blockType).size }) := by
  obtain ⟨blockLength, blockVersion, fields⟩ := r
  have r1 := Cursor.readUInt16BE_append_uint16BE pre
    (uint16BE blockLength ++ (uint16BE blockVersion ++ encodeFields fields) ++ suffix) blockType
  have r2 := Cursor.readUInt16BE_append_uint16BE (pre ++ uint16BE blockType)
    (uint16BE blockVersion ++ encodeFields fields ++ suffix) blockLength
  have r3 := Cursor.readUInt16BE_append_uint16BE (pre ++ uint16BE blockType ++ uint16BE blockLength)
    (encodeFields fields ++ suffix) blockVersion
  have r4 := decodeFields_encode widths fields
    (pre ++ uint16BE blockType ++ uint16BE blockLength ++ uint16BE blockVersion) suffix hfit
  simp only [ByteArray.size_append, ByteArray.append_assoc, uint16BE_size] at r1 r2 r3 r4
  simp only [decodeImRecord, ImRecord.encode, ByteArray.append_assoc, bind, Except.bind]
  rw [r1]
  simp only [ne_eq, not_true_eq_false, ite_false]
  rw [r2]
  simp only
  rw [r3]
  simp only
  rw [r4]
  simp only [pure, Except.pure, ByteArray.size_append, uint16BE_size, Except.ok.injEq, Prod.mk.injEq,
    Cursor.mk.injEq, true_and]
  omega

/-! ## Canonical form -/

/-- An accepted field list has the widths asked for and is exactly the input bytes it
    covered. -/
theorem decodeFields_canonical : ∀ (widths : List Nat) (cursor next : Cursor) (fields : List ByteArray),
    decodeFields widths cursor = .ok (fields, next) →
    FieldsFit widths fields ∧ next.data = cursor.data ∧ cursor.offset ≤ next.offset ∧
      cursor.data.extract cursor.offset next.offset = encodeFields fields
  | [], cursor, next, fields, h => by
    simp only [decodeFields, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨trivial, rfl, Nat.le_refl _, by simp [encodeFields]⟩
  | width :: widths, cursor, next, fields, h => by
    simp only [decodeFields, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i r1 hr1
      obtain ⟨field, c1⟩ := r1
      split at h
      · cases h
      · rename_i r2 hr2
        obtain ⟨rest, c2⟩ := r2
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hv, hn⟩ := Cursor.readBytes_value _ _ _ _ hr1
        have hs := Cursor.readBytes_size _ _ _ _ hr1
        have hnext := Cursor.readBytes_next _ _ _ _ hr1
        obtain ⟨hfit, hdata, hle, hextract⟩ := decodeFields_canonical widths _ _ _ hr2
        subst hn
        simp only at hdata hle hextract
        refine ⟨⟨hs, hfit⟩, hdata, by omega, ?_⟩
        simp only [encodeFields]
        rw [hv, ← hextract, ByteArray.extract_append_extract_of_le _ (by omega) hle]

/-- The bytes `decodeImRecord` accepts: the block type, BlockLength, BlockVersion and the
    fields at their widths. -/
def ImRecord.Form (blockType : UInt16) (widths : List Nat) (r : ImRecord) (input : ByteArray) : Prop :=
  FieldsFit widths r.fields ∧ input = r.encode blockType

/-- An accepted record is exactly its encoding, of the widths its block type gives; only
    BlockLength and BlockVersion are free. -/
theorem decodeImRecord_canonical (blockType : UInt16) (widths : List Nat) (cursor next : Cursor)
    (r : ImRecord) (h : decodeImRecord blockType widths cursor = .ok (r, next)) :
    next.data = cursor.data ∧ cursor.offset ≤ next.offset ∧
      ImRecord.Form blockType widths r (cursor.data.extract cursor.offset next.offset) := by
  simp only [decodeImRecord, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i r1 hr1
    obtain ⟨found, c1⟩ := r1
    split at h
    · cases h
    · rename_i hfound
      simp only [ne_eq, Decidable.not_not] at hfound
      subst hfound
      split at h
      · cases h
      · rename_i r2 hr2
        obtain ⟨blockLength, c2⟩ := r2
        split at h
        · cases h
        · rename_i r3 hr3
          obtain ⟨blockVersion, c3⟩ := r3
          split at h
          · cases h
          · rename_i r4 hr4
            obtain ⟨fields, c4⟩ := r4
            simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨hl1, hv1, rfl⟩ := Cursor.readUInt16BE_value _ _ _ hr1
            obtain ⟨hl2, hv2, rfl⟩ := Cursor.readUInt16BE_value _ _ _ hr2
            obtain ⟨hl3, hv3, rfl⟩ := Cursor.readUInt16BE_value _ _ _ hr3
            obtain ⟨hfit, hdata, hle, hextract⟩ := decodeFields_canonical widths _ _ _ hr4
            simp only at hl2 hl3 hdata hle hextract hv2 hv3
            refine ⟨hdata, by omega, hfit, ?_⟩
            have e1 := ByteArray.extract_two_uint16BE cursor.data cursor.offset hl1
            have e2 := ByteArray.extract_two_uint16BE cursor.data (cursor.offset + 2) hl2
            have e3 := ByteArray.extract_two_uint16BE cursor.data (cursor.offset + 2 + 2) hl3
            rw [← hv1] at e1
            rw [← hv2] at e2
            rw [← hv3] at e3
            simp only [ImRecord.encode]
            rw [← e1, ← e2, ← e3, ← hextract,
              ByteArray.extract_append_extract_of_le _ (by omega) hle,
              ByteArray.extract_append_extract_of_le _ (by omega) (by omega),
              ByteArray.extract_append_extract_of_le _ (by omega) (by omega)]

/-- The record a TIA-style I&M0 encoding builds from its parts. -/
def im0Fields (vendorId : UInt16) (v : Im0) (tail : ByteArray) : List ByteArray :=
  [uint16BE vendorId, v.orderNumber, v.serialNumber, uint16BE v.hardwareRevision,
    bytes #[v.firmwarePrefix, v.firmware.1, v.firmware.2.1, v.firmware.2.2], tail]

/-- An I&M0 record built from a reading reads back as that reading. -/
theorem decodeIm0_encode (header : UInt16 × UInt16) (vendorId : UInt16) (v : Im0) (tail suffix : ByteArray)
    (horder : v.orderNumber.size = 20) (hserial : v.serialNumber.size = 16) (htail : tail.size = 10)
    (hprefix : v.firmwarePrefix ∈ firmwarePrefixes) :
    decodeIm0 (ImRecord.encode im0BlockType
      { blockLength := header.1, blockVersion := header.2, fields := im0Fields vendorId v tail } ++ suffix) =
      .ok v := by
  have hfit : FieldsFit im0Widths (im0Fields vendorId v tail) := by
    simp [FieldsFit, im0Widths, im0Fields, horder, hserial, htail, uint16BE_size]
  have hr := decodeImRecord_encode im0BlockType im0Widths
    { blockLength := header.1, blockVersion := header.2, fields := im0Fields vendorId v tail }
    ByteArray.empty suffix hfit
  simp only [ByteArray.empty_append, ByteArray.size_empty] at hr
  simp only [decodeIm0, bind, Except.bind]
  rw [hr]
  simp only [im0Fields, im0OfFields]
  have hw : Cursor.readUInt16BE { data := uint16BE v.hardwareRevision } =
      .ok (v.hardwareRevision, { data := uint16BE v.hardwareRevision, offset := 2 }) := by
    have := Cursor.readUInt16BE_append_uint16BE ByteArray.empty ByteArray.empty v.hardwareRevision
    simpa using this
  rw [hw]
  simp [bytes, hprefix]

/-! ## Text records and GetVarSubstreamed replies

`decodeImText` keeps a record's fields. `decodeVariableReply` and `decodeClockReply` are
lossy: they keep the value's datatype and bytes (or the clock), drop a BLOB's root id and
a flags byte `0x80`, and ignore whatever follows the value. Their theorems characterise
the payloads they accept. -/

/-- A text record of fields of the right widths reads back as its fields, whatever
    follows it. -/
theorem decodeImText_encode (blockType : UInt16) (widths : List Nat) (r : ImRecord)
    (suffix : ByteArray) (hfit : FieldsFit widths r.fields) :
    decodeImText blockType widths (r.encode blockType ++ suffix) = .ok r.fields := by
  have hr := decodeImRecord_encode blockType widths r ByteArray.empty suffix hfit
  simp only [ByteArray.empty_append, ByteArray.size_empty] at hr
  simp only [decodeImText, bind, Except.bind]
  rw [hr]
  rfl

/-- The fields `decodeImText` returns are those of a record that is exactly the start of
    the input: its header and the fields at their widths. -/
theorem decodeImText_canonical (blockType : UInt16) (widths : List Nat) (record : ByteArray)
    (fields : List ByteArray) (h : decodeImText blockType widths record = .ok fields) :
    ∃ r stop, r.fields = fields ∧ ImRecord.Form blockType widths r (record.extract 0 stop) := by
  simp only [decodeImText, bind, Except.bind] at h
  split at h
  · contradiction
  · rename_i _ result hr
    obtain ⟨r, next⟩ := result
    simp only [pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨-, -, hform⟩ := decodeImRecord_canonical blockType widths _ _ _ hr
    exact ⟨r, next.offset, h, hform⟩

/-- The value of an accepted GetVarSubstreamed reply: the payload starts with a zero
    return value in any 64-bit VLQ form, an optional zero marker, and the value in an
    accepted PValue form (`decodePValue_canonical`). -/
theorem variableValue_spec (payload : ByteArray) (afterReturn next : Cursor) (value : PValue)
    (h1 : Vlq.decodeUInt64 { data := payload } = .ok (0, afterReturn))
    (h2 : decodePValue (valueStart variableHeader afterReturn) = .ok (value, next)) :
    ∃ returnBytes marker flags body,
      payload.extract 0 next.offset = returnBytes ++ marker ++ bytes #[flags, value.datatype] ++ body ∧
      Vlq.UInt64Form 0 returnBytes ∧ (marker = ByteArray.empty ∨ marker = bytes #[0x00]) ∧
      (flags = 0x00 ∨ flags = 0x80) ∧ value.BodyForm body := by
  obtain ⟨hd1, hle1, hf1⟩ := Vlq.decodeUInt64_form _ _ _ h1
  simp only at hd1 hle1 hf1
  obtain ⟨hds, hstart⟩ := valueStart_spec variableHeader afterReturn
  rw [hd1] at hds hstart
  have hmarker : payload.extract afterReturn.offset (valueStart variableHeader afterReturn).offset =
        ByteArray.empty ∨
      payload.extract afterReturn.offset (valueStart variableHeader afterReturn).offset = bytes #[0x00] := by
    rcases hstart with hsame | ⟨hnext, hzeroByte⟩
    · exact Or.inl (by rw [hsame]; exact extract_self _ _)
    · exact Or.inr (by rw [hnext]; exact hzeroByte)
  have hstartle : afterReturn.offset ≤ (valueStart variableHeader afterReturn).offset := by
    rcases hstart with hsame | ⟨hnext, -⟩ <;> omega
  obtain ⟨hd2, hle2, flags, body, hflags, hext, hbody⟩ := decodePValue_canonical _ _ _ h2
  rw [hds] at hd2 hext
  refine ⟨_, _, flags, body, ?_, hf1, hmarker, hflags, hbody⟩
  rw [ByteArray.append_assoc (b := bytes #[flags, value.datatype]), ← hext,
    ByteArray.extract_append_extract_of_le _ (by omega) hstartle,
    ByteArray.extract_append_extract_of_le _ (by omega) hle2]

/-- An accepted variable reply is a zero return value, an optional zero marker and an
    accepted PValue whose datatype and bytes are what the decoder returns; the bytes after
    `consumed` are not read. -/
theorem decodeVariableReply_canonical (payload : ByteArray) (datatype : UInt8) (raw : ByteArray)
    (h : decodeVariableReply payload = .ok (datatype, raw)) :
    ∃ consumed returnBytes marker flags body, ∃ value : PValue,
      payload.extract 0 consumed = returnBytes ++ marker ++ bytes #[flags, value.datatype] ++ body ∧
      Vlq.UInt64Form 0 returnBytes ∧ (marker = ByteArray.empty ∨ marker = bytes #[0x00]) ∧
      (flags = 0x00 ∨ flags = 0x80) ∧ value.BodyForm body ∧
      datatype = value.datatype ∧ raw = value.rawBytes := by
  simp only [decodeVariableReply, bind, Except.bind] at h
  split at h
  · contradiction
  · rename_i _ r1 h1
    obtain ⟨rv, c1⟩ := r1
    rcases ite_eq_cases h with ⟨-, h⟩ | ⟨hzero, h⟩
    · simp [throw, throwThe, MonadExceptOf.throw] at h
    · have hzero : rv = 0 := by simpa using hzero
      subst hzero
      split at h
      · contradiction
      · rename_i _ r2 h2
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨returnBytes, marker, flags, body, hext, hf, hm, hfl, hb⟩ :=
          variableValue_spec payload c1 r2.snd r2.fst h1 h2
        exact ⟨_, returnBytes, marker, flags, body, r2.fst, hext, hf, hm, hfl, hb, rfl, rfl⟩

/-- An accepted clock reply is a zero return value, an optional zero marker and a
    Timestamp PValue holding the returned nanoseconds; the bytes after `consumed` are not
    read. -/
theorem decodeClockReply_canonical (payload : ByteArray) (nanoseconds : UInt64)
    (h : decodeClockReply payload = .ok nanoseconds) :
    ∃ consumed returnBytes marker flags body,
      payload.extract 0 consumed =
        returnBytes ++ marker ++ bytes #[flags, (PValue.timestamp nanoseconds).datatype] ++ body ∧
      Vlq.UInt64Form 0 returnBytes ∧ (marker = ByteArray.empty ∨ marker = bytes #[0x00]) ∧
      (flags = 0x00 ∨ flags = 0x80) ∧ (PValue.timestamp nanoseconds).BodyForm body := by
  simp only [decodeClockReply, bind, Except.bind] at h
  split at h
  · contradiction
  · rename_i _ r1 h1
    obtain ⟨rv, c1⟩ := r1
    rcases ite_eq_cases h with ⟨-, h⟩ | ⟨hzero, h⟩
    · simp [throw, throwThe, MonadExceptOf.throw] at h
    · have hzero : rv = 0 := by simpa using hzero
      subst hzero
      split at h
      · contradiction
      · rename_i _ r2 h2
        obtain ⟨v, c2⟩ := r2
        cases v <;> simp [throw, throwThe, MonadExceptOf.throw, pure, Except.pure] at h
        subst h
        obtain ⟨returnBytes, marker, flags, body, hext, hf, hm, hfl, hb⟩ :=
          variableValue_spec payload c1 c2 _ h1 h2
        exact ⟨_, returnBytes, marker, flags, body, hext, hf, hm, hfl, hb⟩

end LeanS7CommPlus
