import LeanS7.Binary
import LeanS7CommPlus.Vlq
import LeanS7CommPlus.PValue
import LeanS7CommPlus.TlsLegitimation
import LeanS7CommPlus.Devices
import LeanS7CommPlus.Tree

/-!
# Session information

What s7commplus reports about a session from the replies of the handshake, without an
extra request:

- `server_session_roles` and the role behind `secured_session`: attributes 305 and 299 of
  the CreateObject reply (`CreateObjectReply.roles`, `.role`, in `Session.lean`);
- `session_oms_version`: elements 315 (SystemOMS) and 316 (ProjectOMS) of the
  ServerSessionVersion struct, read by walking its elements at their boundaries as
  s7commplus `iter_struct_elements` does (`structElements`, `sessionOmsVersion`);
- `device_info`: the device string of the ServerSessionVersion (`sessionVersionString`)
  split into order number and firmware, with the module name and family from s7commplus's
  device table (`deviceInfo`, `Devices.lean`).

`protection_level` is `decodeProtectionLevel` (`TlsLegitimation.lean`). `integration/fuzz.py`
compares `sessioninfo` and `createobj` with s7commplus.
-/

namespace LeanS7CommPlus

open LeanS7

/-! ## ServerSessionVersion elements -/

/-- An element of a struct value: its key, flags and datatype, and its value when it is a
    scalar UDInt. -/
structure StructElement where
  key : UInt32
  flags : UInt8
  datatype : UInt8
  udint : Option UInt32
  deriving BEq, Repr

/-- The element types whose value is a VLQ byte length and that many bytes, as
    s7commplus `_LENGTH_PREFIXED_ELEMENT_TYPES` reads them: WSTRING, BLOB and S7STRING. -/
def lengthPrefixed (datatype : UInt8) : Bool :=
  datatype == DataType.wstring || datatype == DataType.blob || datatype == 0x19

/-- The elements from `offset` on; `fuel` bounds their number. The walk stops at the
    terminator (key 0), at an element whose length it cannot tell and at damage,
    keeping what it read before. -/
def structElementsFrom (raw : ByteArray) : Nat → Nat → List StructElement
  | 0, _ => []
  | fuel + 1, offset =>
    if raw.size ≤ offset then [] else
    match Vlq.decodeUInt32 { data := raw, offset } with
    | .error _ => []
    | .ok (key, c) =>
      if key = 0 then [] else
      match c.readUInt8 with
      | .error _ => []
      | .ok (flags, c) =>
        match c.readUInt8 with
        | .error _ => []
        | .ok (datatype, c) =>
          if flags &&& 0x10 = 0 ∧ datatype = DataType.udint then
            match Vlq.decodeUInt32 c with
            | .error _ => []
            | .ok (value, v) => { key, flags, datatype, udint := some value } :: structElementsFrom raw fuel v.offset
          else if flags &&& 0x10 = 0 ∧ lengthPrefixed datatype then
            match Vlq.decodeUInt32 c with
            | .error _ => []
            | .ok (length, v) =>
              if raw.size < v.offset + length.toNat then []
              else { key, flags, datatype, udint := none } :: structElementsFrom raw fuel (v.offset + length.toNat)
          else []

/-- The elements of a struct typed value, `[flags][STRUCT][u32 struct id][elements][0]`;
    none when the value is not a struct. -/
def structElements (raw : ByteArray) : List StructElement :=
  if raw.size < 2 ∨ raw.data[1]? ≠ some 0x17 then [] else structElementsFrom raw (raw.size + 1) 6

/-- The last scalar UDInt element with this key. -/
def lastUDInt (key : UInt32) : List StructElement → Option UInt32
  | [] => none
  | element :: rest =>
    match lastUDInt key rest with
    | some later => some later
    | none => if element.key = key then element.udint else none

def sessionVersionSystemOms : UInt32 := 315
def sessionVersionProjectOms : UInt32 := 316

/-- (SystemOMS, ProjectOMS) of a ServerSessionVersion, as s7commplus
    `extract_session_oms_version` reads them: `none` without a SystemOMS element, and a
    ProjectOMS of `none` when element 316 is absent (an explicit 0 means no project). -/
def sessionOmsVersion (raw : ByteArray) : Option (UInt32 × Option UInt32) :=
  let elements := structElements raw
  (lastUDInt sessionVersionSystemOms elements).map fun system =>
    (system, lastUDInt sessionVersionProjectOms elements)

/-! ## The device string -/

/-- The characters Python's `str.isspace` accepts, which `str.strip` removes. -/
def isPythonSpace (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || (0x1c ≤ n && n ≤ 0x20) || n == 0x85 || n == 0xa0 || n == 0x1680 ||
    (0x2000 ≤ n && n ≤ 0x200a) || n == 0x2028 || n == 0x2029 || n == 0x202f || n == 0x205f ||
    n == 0x3000

/-- Python's `str.strip()`. -/
def pythonStrip (text : String) : String :=
  String.ofList ((text.toList.dropWhile isPythonSpace).reverse.dropWhile isPythonSpace).reverse

/-- What a PLC's device string says about it (s7commplus `DeviceInfo`). -/
structure DeviceInfo where
  deviceString : String
  orderNumber : String
  firmware : String
  name : Option String
  family : Option String
  deriving BEq, Repr

/-- The module name and family of an order number in s7commplus's device table. -/
def lookupDevice (orderNumber : String) : Option (String × Option String) :=
  (deviceTable.find? (·.1 == orderNumber)).map (·.2)

/-- Split a device string `<series>;<order number>;<firmware>` as s7commplus
    `parse_device_string` does: every field stripped, at least three fields, a nonempty
    order number (the second) and the firmware the last. -/
def deviceOfFields (deviceString : String) : List String → Option DeviceInfo
  | fields@(_ :: orderNumber :: _ :: _) =>
    if orderNumber.isEmpty then none
    else
      some { deviceString, orderNumber, firmware := fields.getLast?.getD "",
             name := (lookupDevice orderNumber).map (·.1), family := (lookupDevice orderNumber).bind (·.2) }
  | _ => none

def parseDeviceString (deviceString : String) : Option DeviceInfo :=
  deviceOfFields deviceString ((deviceString.splitOn ";").map pythonStrip)

/-- s7commplus `device_info`: the device string of a ServerSessionVersion, split. -/
def deviceInfo (serverSessionVersion : ByteArray) : Option DeviceInfo :=
  (sessionVersionString serverSessionVersion).bind parseDeviceString

/-! ## Properties -/

/-- A device string that parses has a nonempty order number, its second field, and keeps
    the string as sent. -/
theorem parseDeviceString_spec (deviceString : String) (info : DeviceInfo)
    (h : parseDeviceString deviceString = some info) :
    info.deviceString = deviceString ∧ info.orderNumber ≠ "" ∧
      ((deviceString.splitOn ";").map pythonStrip)[1]? = some info.orderNumber := by
  unfold parseDeviceString at h
  generalize (deviceString.splitOn ";").map pythonStrip = fields at h ⊢
  match fields, h with
  | _ :: orderNumber :: _ :: _, h =>
    simp only [deviceOfFields] at h
    split at h
    · contradiction
    · rename_i hempty
      injection h with h
      subst h
      refine ⟨rfl, ?_, rfl⟩
      intro heq
      simp only at heq
      exact hempty (by simp [heq])

/-- A name and family come only from the device table. -/
theorem parseDeviceString_name (deviceString : String) (info : DeviceInfo)
    (h : parseDeviceString deviceString = some info) :
    info.name = (lookupDevice info.orderNumber).map (·.1) ∧
      info.family = (lookupDevice info.orderNumber).bind (·.2) := by
  unfold parseDeviceString at h
  generalize (deviceString.splitOn ";").map pythonStrip = fields at h
  match fields, h with
  | _ :: _ :: _ :: _, h =>
    simp only [deviceOfFields] at h
    split at h
    · contradiction
    · injection h with h
      subst h
      exact ⟨rfl, rfl⟩

/-- The terminator ends the walk. -/
theorem structElementsFrom_terminator (pre suffix : ByteArray) (fuel : Nat) :
    structElementsFrom (pre ++ (Vlq.encodeUInt32 0 ++ suffix)) (fuel + 1) pre.size = [] := by
  have hsize := (Vlq.encodeUInt32_size 0).1
  unfold structElementsFrom
  rw [Vlq.decodeUInt32_encodeUInt32]
  simp [ByteArray.size_append]

/-- A scalar UDInt element is read with its value, and the walk goes on after it. -/
theorem structElementsFrom_udint (pre suffix : ByteArray) (key value : UInt32) (fuel : Nat) (hkey : key ≠ 0) :
    structElementsFrom
        (pre ++ (Vlq.encodeUInt32 key ++ (bytes #[0x00] ++ (bytes #[DataType.udint] ++ (Vlq.encodeUInt32 value ++ suffix)))))
        (fuel + 1) pre.size =
      { key, flags := 0x00, datatype := DataType.udint, udint := some value } ::
        structElementsFrom
          (pre ++ (Vlq.encodeUInt32 key ++ (bytes #[0x00] ++ (bytes #[DataType.udint] ++ (Vlq.encodeUInt32 value ++ suffix)))))
          fuel (pre.size + (Vlq.encodeUInt32 key).size + 1 + 1 + (Vlq.encodeUInt32 value).size) := by
  have hk := (Vlq.encodeUInt32_size key).1
  conv => lhs; unfold structElementsFrom
  have hlen : ¬ (pre ++ (Vlq.encodeUInt32 key ++ (bytes #[0x00] ++ (bytes #[DataType.udint] ++
      (Vlq.encodeUInt32 value ++ suffix))))).size ≤ pre.size := by
    simp [ByteArray.size_append]; omega
  simp only [hlen, ↓reduceIte]
  rw [Vlq.decodeUInt32_encodeUInt32]
  simp only [hkey, ↓reduceIte]
  have e1 : pre ++ (Vlq.encodeUInt32 key ++ (bytes #[0x00] ++ (bytes #[DataType.udint] ++ (Vlq.encodeUInt32 value ++ suffix)))) =
      (pre ++ Vlq.encodeUInt32 key) ++ (bytes #[0x00] ++ (bytes #[DataType.udint] ++ (Vlq.encodeUInt32 value ++ suffix))) := by
    simp [ByteArray.append_assoc]
  have s1 : pre.size + (Vlq.encodeUInt32 key).size = (pre ++ Vlq.encodeUInt32 key).size := by
    simp [ByteArray.size_append]
  rw [e1, s1, Cursor.readUInt8_append_byte]
  simp only
  have e2 : (pre ++ Vlq.encodeUInt32 key) ++ (bytes #[0x00] ++ (bytes #[DataType.udint] ++ (Vlq.encodeUInt32 value ++ suffix))) =
      ((pre ++ Vlq.encodeUInt32 key) ++ bytes #[0x00]) ++ (bytes #[DataType.udint] ++ (Vlq.encodeUInt32 value ++ suffix)) := by
    simp [ByteArray.append_assoc]
  have s2 : (pre ++ Vlq.encodeUInt32 key).size + 1 = ((pre ++ Vlq.encodeUInt32 key) ++ bytes #[0x00]).size := by
    simp [ByteArray.size_append, bytes_size]
  rw [e2, s2, Cursor.readUInt8_append_byte]
  simp only
  have e3 : ((pre ++ Vlq.encodeUInt32 key) ++ bytes #[0x00]) ++ (bytes #[DataType.udint] ++ (Vlq.encodeUInt32 value ++ suffix)) =
      (((pre ++ Vlq.encodeUInt32 key) ++ bytes #[0x00]) ++ bytes #[DataType.udint]) ++ (Vlq.encodeUInt32 value ++ suffix) := by
    simp [ByteArray.append_assoc]
  have s3 : ((pre ++ Vlq.encodeUInt32 key) ++ bytes #[0x00]).size + 1 =
      (((pre ++ Vlq.encodeUInt32 key) ++ bytes #[0x00]) ++ bytes #[DataType.udint]).size := by
    simp [ByteArray.size_append, bytes_size]
  have hcond : (0x00 : UInt8) &&& 0x10 = 0 := by decide
  simp only [hcond, and_true, ↓reduceIte]
  rw [e3, s3, Vlq.decodeUInt32_encodeUInt32]

/-- A scalar UDInt struct element, `[VLQ key][0x00][UDINT][VLQ value]`. -/
def udintElement (key value : UInt32) : ByteArray :=
  Vlq.encodeUInt32 key ++ (bytes #[0x00] ++ (bytes #[DataType.udint] ++ Vlq.encodeUInt32 value))

theorem structElementsFrom_udintElement (pre suffix : ByteArray) (key value : UInt32) (fuel : Nat)
    (hkey : key ≠ 0) :
    structElementsFrom (pre ++ (udintElement key value ++ suffix)) (fuel + 1) pre.size =
      { key, flags := 0x00, datatype := DataType.udint, udint := some value } ::
        structElementsFrom (pre ++ (udintElement key value ++ suffix)) fuel (pre ++ udintElement key value).size := by
  have e : pre ++ (udintElement key value ++ suffix) =
      pre ++ (Vlq.encodeUInt32 key ++ (bytes #[0x00] ++ (bytes #[DataType.udint] ++ (Vlq.encodeUInt32 value ++ suffix)))) := by
    simp [udintElement, ByteArray.append_assoc]
  rw [e, structElementsFrom_udint _ _ _ _ _ hkey]
  congr 1
  simp only [udintElement, ByteArray.size_append, bytes_size, List.size_toArray, List.length_singleton]
  congr 1
  omega

/-- A ServerSessionVersion struct with a SystemOMS and a ProjectOMS element. -/
def omsVersionStruct (structId system project : UInt32) : ByteArray :=
  structHeader structId ++ (udintElement sessionVersionSystemOms system ++
    (udintElement sessionVersionProjectOms project ++ Vlq.encodeUInt32 0))

/-- The walk reads back both elements of such a struct, so `sessionOmsVersion` gives the
    versions it was built with. -/
theorem sessionOmsVersion_omsVersionStruct (structId system project : UInt32) :
    sessionOmsVersion (omsVersionStruct structId system project) = some (system, some project) := by
  have hheader : (structHeader structId).size = 6 := by simp [structHeader, bytes_size, ByteArray.size_append]
  have h315 : sessionVersionSystemOms ≠ 0 := by decide
  have h316 : sessionVersionProjectOms ≠ 0 := by decide
  have hsize : 6 ≤ (omsVersionStruct structId system project).size := by
    simp only [omsVersionStruct, ByteArray.size_append, hheader]; omega
  have hsecond : (omsVersionStruct structId system project).data[1]? = some 0x17 := by
    simp [omsVersionStruct, structHeader, bytes, ByteArray.data_append, Array.getElem?_append_left]
  have hwalk : structElements (omsVersionStruct structId system project) =
      [{ key := sessionVersionSystemOms, flags := 0x00, datatype := DataType.udint, udint := some system },
       { key := sessionVersionProjectOms, flags := 0x00, datatype := DataType.udint, udint := some project }] := by
    unfold structElements
    have hnot : ¬((omsVersionStruct structId system project).size < 2 ∨
        (omsVersionStruct structId system project).data[1]? ≠ some 0x17) := by
      intro h; rcases h with h | h; omega; exact h hsecond
    simp only [hnot, ↓reduceIte]
    obtain ⟨k, hk⟩ : ∃ k, (omsVersionStruct structId system project).size + 1 = k + 1 + 1 + 1 :=
      ⟨(omsVersionStruct structId system project).size - 2, by omega⟩
    rw [hk, show (6 : Nat) = (structHeader structId).size from hheader.symm]
    unfold omsVersionStruct
    rw [structElementsFrom_udintElement _ _ _ _ _ h315]
    have e2 : structHeader structId ++ (udintElement sessionVersionSystemOms system ++
        (udintElement sessionVersionProjectOms project ++ Vlq.encodeUInt32 0)) =
        (structHeader structId ++ udintElement sessionVersionSystemOms system) ++
          (udintElement sessionVersionProjectOms project ++ Vlq.encodeUInt32 0) := by
      simp [ByteArray.append_assoc]
    rw [e2, structElementsFrom_udintElement _ _ _ _ _ h316]
    have e3 : (structHeader structId ++ udintElement sessionVersionSystemOms system) ++
        (udintElement sessionVersionProjectOms project ++ Vlq.encodeUInt32 0) =
        ((structHeader structId ++ udintElement sessionVersionSystemOms system) ++
          udintElement sessionVersionProjectOms project) ++ (Vlq.encodeUInt32 0 ++ ByteArray.empty) := by
      simp [ByteArray.append_assoc]
    rw [e3, structElementsFrom_terminator]
  have hne : (sessionVersionProjectOms = sessionVersionSystemOms) = False := by decide
  simp [sessionOmsVersion, hwalk, lastUDInt, hne]

end LeanS7CommPlus
