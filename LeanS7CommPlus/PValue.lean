import LeanS7.Binary
import LeanS7CommPlus.Vlq
import LeanS7CommPlus.VlqSigned
import LeanS7CommPlus.Reads

/-!
# Typed values (PValues)

A PValue is a flags byte, a datatype byte and the value. This module covers scalar
values, BLOBs and WSTRINGs with flags `0x00`. Arrays (flags `0x10`) and structs come
later: the Python reference is inconsistent for both (64-bit VLQ array elements are
read with the 32-bit reader, and `skip_typed_value` does not handle packed structs),
so their wire format is pinned with evidence first.

Value encodings, from `s7commplus/codec.py` (`encode_pvalue_typed`,
`decode_pvalue_to_bytes`):

- fixed width, big-endian: BOOL, USINT, BYTE, SINT (1), UINT, WORD, INT (2), DWORD,
  REAL, RID (4), LWORD, LREAL, TIMESTAMP (8);
- VLQ: UDINT and AID (unsigned 32), ULINT (unsigned 64), DINT (signed 32), LINT and
  TIMESPAN (signed 64);
- BLOB: a VLQ root id, a VLQ length and the bytes. A root id of 2 or more is a type-safe
  BLOB (`codec.decode_blob_element`): an eight-byte header and VLQ flags come between the
  root id and the length. The flags are `0x02` (S7-1500 FW V2.9), `0x83` (a CPU 1512SP
  F-1 PN FW V1.8.4, sent as `81 03`) or `0x03` (accepted by the reference, unverified).
  With flags `0` no length follows: members, a key and a plain BLOB each, up to the key 0
  (see "Type-safe BLOBs with flags 0" below). Other flags are refused;
- WSTRING: a VLQ length and the UTF-8 bytes. They are kept as bytes; checking that
  they are valid UTF-8 is a separate concern.

SINT and INT are kept as their bit patterns, REAL and LREAL as their IEEE bits.
-/

namespace LeanS7CommPlus

open LeanS7

namespace DataType
def null : UInt8 := 0x00
def bool : UInt8 := 0x01
def usint : UInt8 := 0x02
def uint : UInt8 := 0x03
def udint : UInt8 := 0x04
def ulint : UInt8 := 0x05
def sint : UInt8 := 0x06
def int : UInt8 := 0x07
def dint : UInt8 := 0x08
def lint : UInt8 := 0x09
def byte : UInt8 := 0x0a
def word : UInt8 := 0x0b
def dword : UInt8 := 0x0c
def lword : UInt8 := 0x0d
def real : UInt8 := 0x0e
def lreal : UInt8 := 0x0f
def timestamp : UInt8 := 0x10
def timespan : UInt8 := 0x11
def rid : UInt8 := 0x12
def aid : UInt8 := 0x13
def blob : UInt8 := 0x14
def wstring : UInt8 := 0x15
end DataType

inductive PValue where
  | null
  | bool (raw : UInt8)
  | usint (value : UInt8)
  | uint (value : UInt16)
  | udint (value : UInt32)
  | ulint (value : UInt64)
  | sint (bits : UInt8)
  | int (bits : UInt16)
  | dint (value : Int32)
  | lint (value : Int64)
  | byte (value : UInt8)
  | word (value : UInt16)
  | dword (value : UInt32)
  | lword (value : UInt64)
  | real (bits : UInt32)
  | lreal (bits : UInt64)
  | timestamp (value : UInt64)
  | timespan (value : Int64)
  | rid (value : UInt32)
  | aid (value : UInt32)
  | blob (root : UInt32) (data : ByteArray)
  /-- A type-safe BLOB: root id 2 or more, the eight-byte header and the flags. -/
  | typedBlob (root : UInt32) (header : UInt64) (flags : UInt32) (data : ByteArray)
  /-- A type-safe BLOB with flags 0: root id 2 or more, the eight-byte header, then members
      (a key and a value each) up to the key 0, kept as the bytes sent. -/
  | typedBlobMembers (root : UInt32) (header : UInt64) (members : ByteArray)
  | wstring (utf8 : ByteArray)
  deriving BEq

/-- The datatype byte of a value. -/
def PValue.datatype : PValue → UInt8
  | .null => DataType.null
  | .bool _ => DataType.bool
  | .usint _ => DataType.usint
  | .uint _ => DataType.uint
  | .udint _ => DataType.udint
  | .ulint _ => DataType.ulint
  | .sint _ => DataType.sint
  | .int _ => DataType.int
  | .dint _ => DataType.dint
  | .lint _ => DataType.lint
  | .byte _ => DataType.byte
  | .word _ => DataType.word
  | .dword _ => DataType.dword
  | .lword _ => DataType.lword
  | .real _ => DataType.real
  | .lreal _ => DataType.lreal
  | .timestamp _ => DataType.timestamp
  | .timespan _ => DataType.timespan
  | .rid _ => DataType.rid
  | .aid _ => DataType.aid
  | .blob _ _ => DataType.blob
  | .typedBlob _ _ _ _ => DataType.blob
  | .typedBlobMembers _ _ _ => DataType.blob
  | .wstring _ => DataType.wstring

/-- A VLQ length followed by the bytes. -/
def encodeBytes (data : ByteArray) : ByteArray :=
  Vlq.encodeUInt32 (UInt32.ofNat data.size) ++ data

def decodeBytes (cursor : Cursor) : Except DecodeError (ByteArray × Cursor) := do
  let (length, cursor) ← Vlq.decodeUInt32 cursor
  cursor.readBytes length.toNat

/-- The value bytes after the flags and datatype bytes. -/
def PValue.encodeBody : PValue → ByteArray
  | .null => ByteArray.empty
  | .bool raw => bytes #[raw]
  | .usint value => bytes #[value]
  | .uint value => uint16BE value
  | .udint value => Vlq.encodeUInt32 value
  | .ulint value => Vlq.encodeUInt64 value
  | .sint bits => bytes #[bits]
  | .int bits => uint16BE bits
  | .dint value => Vlq.encodeInt32 value
  | .lint value => Vlq.encodeInt64 value
  | .byte value => bytes #[value]
  | .word value => uint16BE value
  | .dword value => uint32BE value
  | .lword value => uint64BE value
  | .real bits => uint32BE bits
  | .lreal bits => uint64BE bits
  | .timestamp value => uint64BE value
  | .timespan value => Vlq.encodeInt64 value
  | .rid value => uint32BE value
  | .aid value => Vlq.encodeUInt32 value
  | .blob root data => Vlq.encodeUInt32 root ++ encodeBytes data
  | .typedBlob root header flags data =>
    Vlq.encodeUInt32 root ++ uint64BE header ++ Vlq.encodeUInt32 flags ++ encodeBytes data
  | .typedBlobMembers root header members =>
    Vlq.encodeUInt32 root ++ uint64BE header ++ Vlq.encodeUInt32 0 ++ members ++ Vlq.encodeUInt32 0
  | .wstring utf8 => encodeBytes utf8

/-- A scalar PValue: flags `0x00`, the datatype byte and the value bytes. BLOB and
    WSTRING lengths are exact up to 2^32 - 1 bytes. -/
def PValue.encode (value : PValue) : ByteArray :=
  bytes #[0x00, value.datatype] ++ value.encodeBody

/-- The type-safe BLOB flags the reference accepts. -/
def TypedBlobFlags (flags : UInt32) : Prop := flags = 0x02 ∨ flags = 0x03 ∨ flags = 0x83

instance (flags : UInt32) : Decidable (TypedBlobFlags flags) := by
  unfold TypedBlobFlags; infer_instance

/-! ## Type-safe BLOBs with flags 0

Attribute 7921 (root id 1848) of the CPU object of a CPU 1211C FW V4.7, a CPU 1511-1 PN
FW V2.9.9 and a CPU 1512SP F-1 PN FW V4.1.6 (lab, 2026-12-17) is a type-safe BLOB with flags
0: no length follows the flags, but members, each a VLQ key and a value, up to the key 0.
The members seen were 1849 (an empty BLOB) and 1850 (an 84-byte BLOB). The reference
(`codec._type_safe_blob_members`) reads any PValue as a member's value and returns the member
bytes without the ending key. This decoder is stricter: a member's value must be a plain
BLOB (flags byte `0x00`, root id 0 or 1), the only kind seen. -/

/-- One member of a type-safe BLOB with flags 0: a non-zero key and a plain BLOB. -/
structure BlobMember where
  key : UInt32
  root : UInt32
  data : ByteArray

/-- A member's value: flags `0x00`, the BLOB datatype byte, the root id, the length and the bytes. -/
def BlobMember.encodeValue (member : BlobMember) : ByteArray :=
  bytes #[0x00, DataType.blob] ++ (Vlq.encodeUInt32 member.root ++ encodeBytes member.data)

def BlobMember.encode (member : BlobMember) : ByteArray :=
  Vlq.encodeUInt32 member.key ++ member.encodeValue

def encodeMembers : List BlobMember → ByteArray
  | [] => ByteArray.empty
  | member :: rest => member.encode ++ encodeMembers rest

/-- A member the decoder reads back: a non-zero key, a plain BLOB root id and a length that fits. -/
def BlobMember.Fits (member : BlobMember) : Prop :=
  member.key ≠ 0 ∧ member.root ≤ 1 ∧ member.data.size < 2 ^ 32

/-- Member bytes that are the encoding of members that fit. -/
def MembersFit (members : ByteArray) : Prop :=
  ∃ list : List BlobMember, members = encodeMembers list ∧ ∀ member ∈ list, member.Fits

/-- A member's value; returns the cursor after it. -/
def decodeMemberValue (cursor : Cursor) : Except DecodeError Cursor := do
  let (flags, cursor) ← cursor.readUInt8
  if flags = 0x00 then
    let (datatype, cursor) ← cursor.readUInt8
    if datatype = DataType.blob then
      let (root, cursor) ← Vlq.decodeUInt32 cursor
      if root ≤ 1 then
        let (_, cursor) ← decodeBytes cursor
        pure cursor
      else throw (.invalidField cursor.offset s!"unsupported member root id {root}")
    else throw (.invalidField cursor.offset s!"unsupported member datatype {datatype}")
  else throw (.invalidField cursor.offset s!"unsupported member flags {flags}")

/-- Members up to the key 0: the cursor at that key and the cursor after it. Each member
    takes at least one byte, so the length of the input is enough fuel. -/
def scanMembers : Nat → Cursor → Except DecodeError (Cursor × Cursor)
  | 0, cursor => throw (.invalidField cursor.offset "type-safe BLOB members never end")
  | fuel + 1, cursor => do
    let (key, next) ← Vlq.decodeUInt32 cursor
    if key = 0 then pure (cursor, next)
    else
      let next ← decodeMemberValue next
      scanMembers fuel next

/-- A BLOB after its datatype byte: the root id and, for a type-safe BLOB, its header and
    flags, then the length and the bytes, or, for flags 0, the members up to the key 0. -/
def decodeBlobBody (cursor : Cursor) : Except DecodeError (PValue × Cursor) := do
  let (root, cursor) ← Vlq.decodeUInt32 cursor
  if root ≤ 1 then
    let (data, cursor) ← decodeBytes cursor
    pure (.blob root data, cursor)
  else
    let (header, cursor) ← cursor.readUInt64BE
    let (flags, cursor) ← Vlq.decodeUInt32 cursor
    if flags = 0 then
      let (stop, next) ← scanMembers cursor.data.size cursor
      pure (.typedBlobMembers root header (cursor.data.extract cursor.offset stop.offset), next)
    else if TypedBlobFlags flags then
      let (data, cursor) ← decodeBytes cursor
      pure (.typedBlob root header flags data, cursor)
    else throw (.invalidField cursor.offset s!"unsupported type-safe BLOB flags {flags}")

def decodePValueBody (datatype : UInt8) (cursor : Cursor) :
    Except DecodeError (PValue × Cursor) :=
  if datatype = DataType.null then .ok (.null, cursor)
  else if datatype = DataType.bool then (cursor.readUInt8).map fun (v, c) => (.bool v, c)
  else if datatype = DataType.usint then (cursor.readUInt8).map fun (v, c) => (.usint v, c)
  else if datatype = DataType.uint then (cursor.readUInt16BE).map fun (v, c) => (.uint v, c)
  else if datatype = DataType.udint then (Vlq.decodeUInt32 cursor).map fun (v, c) => (.udint v, c)
  else if datatype = DataType.ulint then (Vlq.decodeUInt64 cursor).map fun (v, c) => (.ulint v, c)
  else if datatype = DataType.sint then (cursor.readUInt8).map fun (v, c) => (.sint v, c)
  else if datatype = DataType.int then (cursor.readUInt16BE).map fun (v, c) => (.int v, c)
  else if datatype = DataType.dint then (Vlq.decodeInt32 cursor).map fun (v, c) => (.dint v, c)
  else if datatype = DataType.lint then (Vlq.decodeInt64 cursor).map fun (v, c) => (.lint v, c)
  else if datatype = DataType.byte then (cursor.readUInt8).map fun (v, c) => (.byte v, c)
  else if datatype = DataType.word then (cursor.readUInt16BE).map fun (v, c) => (.word v, c)
  else if datatype = DataType.dword then (cursor.readUInt32BE).map fun (v, c) => (.dword v, c)
  else if datatype = DataType.lword then (cursor.readUInt64BE).map fun (v, c) => (.lword v, c)
  else if datatype = DataType.real then (cursor.readUInt32BE).map fun (v, c) => (.real v, c)
  else if datatype = DataType.lreal then (cursor.readUInt64BE).map fun (v, c) => (.lreal v, c)
  else if datatype = DataType.timestamp then (cursor.readUInt64BE).map fun (v, c) => (.timestamp v, c)
  else if datatype = DataType.timespan then (Vlq.decodeInt64 cursor).map fun (v, c) => (.timespan v, c)
  else if datatype = DataType.rid then (cursor.readUInt32BE).map fun (v, c) => (.rid v, c)
  else if datatype = DataType.aid then (Vlq.decodeUInt32 cursor).map fun (v, c) => (.aid v, c)
  else if datatype = DataType.blob then decodeBlobBody cursor
  else if datatype = DataType.wstring then (decodeBytes cursor).map fun (v, c) => (.wstring v, c)
  else .error (.invalidField cursor.offset s!"unsupported PValue datatype {datatype}")

/-- Decode a scalar PValue. The flags byte is `0x00`, or `0x80`, which a CPU 1512SP F-1 PN
    FW V1.8.4 sets on every value of a read reply (`00 01 80 14 00 08 …` where FW V2.9 sends
    `00 01 00 14 00 08 …`; s7commplus `ArrayKind.from_flags` ignores the bit). Other flags
    (arrays and the rest) are rejected until their encodings are pinned down. -/
def decodePValue (cursor : Cursor) : Except DecodeError (PValue × Cursor) := do
  let (flags, cursor) ← cursor.readUInt8
  if flags != 0x00 && flags != 0x80 then
    throw (.invalidField (cursor.offset - 1) s!"unsupported PValue flags {flags}")
  let (datatype, cursor) ← cursor.readUInt8
  decodePValueBody datatype cursor

/-! ## Round trip -/

/-- BLOB and WSTRING lengths fit their VLQ length field. -/
def PValue.LengthsFit : PValue → Prop
  | .blob root data => root ≤ 1 ∧ data.size < 2 ^ 32
  | .typedBlob root _ flags data => 2 ≤ root ∧ TypedBlobFlags flags ∧ data.size < 2 ^ 32
  | .typedBlobMembers root _ members => 2 ≤ root ∧ MembersFit members
  | .wstring utf8 => utf8.size < 2 ^ 32
  | _ => True

theorem decodeBytes_encodeBytes (data pre suffix : ByteArray) (hsize : data.size < 2 ^ 32) :
    decodeBytes { data := pre ++ (encodeBytes data ++ suffix), offset := pre.size } =
      .ok (data,
        { data := pre ++ (encodeBytes data ++ suffix),
          offset := pre.size + (encodeBytes data).size }) := by
  have hlen : (UInt32.ofNat data.size).toNat = data.size := by
    rw [UInt32.toNat_ofNat']; omega
  unfold decodeBytes encodeBytes
  rw [ByteArray.append_assoc, Vlq.decodeUInt32_encodeUInt32]
  simp only [bind, Except.bind, hlen]
  have h := Cursor.readBytes_append (pre ++ Vlq.encodeUInt32 (UInt32.ofNat data.size)) data suffix
  simp only [ByteArray.append_assoc, ByteArray.size_append] at h
  rw [h]
  simp only [ByteArray.size_append]
  congr 2
  simp only [Cursor.mk.injEq, true_and]
  omega

theorem decodeMemberValue_encodeValue (member : BlobMember) (hroot : member.root ≤ 1)
    (hsize : member.data.size < 2 ^ 32) (pre suffix : ByteArray) :
    decodeMemberValue { data := pre ++ (member.encodeValue ++ suffix), offset := pre.size } =
      .ok { data := pre ++ (member.encodeValue ++ suffix),
            offset := pre.size + member.encodeValue.size } := by
  have hshape : member.encodeValue ++ suffix = bytes #[0x00] ++ (bytes #[DataType.blob] ++
      (Vlq.encodeUInt32 member.root ++ (encodeBytes member.data ++ suffix))) := by
    simp only [BlobMember.encodeValue, bytes_pair, ByteArray.append_assoc]
  have r0 := Cursor.readUInt8_append_byte pre
    (bytes #[DataType.blob] ++ (Vlq.encodeUInt32 member.root ++ (encodeBytes member.data ++ suffix))) 0x00
  have r1 := Cursor.readUInt8_append_byte (pre ++ bytes #[0x00])
    (Vlq.encodeUInt32 member.root ++ (encodeBytes member.data ++ suffix)) DataType.blob
  have r2 := Vlq.decodeUInt32_encodeUInt32 member.root (pre ++ bytes #[0x00] ++ bytes #[DataType.blob])
    (encodeBytes member.data ++ suffix)
  have r3 := decodeBytes_encodeBytes member.data
    (pre ++ bytes #[0x00] ++ bytes #[DataType.blob] ++ Vlq.encodeUInt32 member.root) suffix hsize
  simp only [ByteArray.append_assoc, ByteArray.size_append, bytes_size, List.size_toArray,
    List.length_cons, List.length_nil] at r1 r2 r3
  rw [hshape]
  unfold decodeMemberValue
  rw [r0]
  simp only [bind, Except.bind, ite_true]
  rw [r1]
  simp only [ite_true]
  rw [show pre.size + (0 + 1) + 1 = pre.size + (0 + 1 + (0 + 1)) by omega, r2]
  simp only [hroot, ite_true]
  rw [show pre.size + (0 + 1 + (0 + 1)) + (Vlq.encodeUInt32 member.root).size =
    pre.size + (0 + 1 + (0 + 1 + (Vlq.encodeUInt32 member.root).size)) by omega, r3]
  simp only [pure, Except.pure, BlobMember.encodeValue, ByteArray.size_append, bytes_size,
    List.size_toArray, List.length_cons, List.length_nil, Except.ok.injEq, Cursor.mk.injEq, true_and]
  omega

theorem extract_middle (a b c : ByteArray) :
    (a ++ (b ++ c)).extract a.size (a.size + b.size) = b := by
  apply ByteArray.ext
  simp [ByteArray.extract, ByteArray.data_append, ByteArray.copySlice]
  have h1 : a.data.extract a.size (a.size + b.size) = #[] :=
    Array.extract_empty_of_size_le_start (Nat.le_refl _)
  have h2 : b.data.extract 0 b.size = b.data := Array.extract_size
  rw [h1, h2, Array.empty_append]

theorem encodeMembers_length_le (list : List BlobMember) :
    list.length ≤ (encodeMembers list).size := by
  induction list with
  | nil => simp
  | cons member rest ih =>
    simp only [encodeMembers, BlobMember.encode, BlobMember.encodeValue, ByteArray.size_append,
      bytes_size, List.size_toArray, List.length_cons, List.length_nil]
    omega

/-- Scanning encoded members that fit, followed by the key 0, stops at that key. -/
theorem scanMembers_encode (list : List BlobMember) (hfit : ∀ member ∈ list, member.Fits)
    (fuel : Nat) (hfuel : list.length < fuel) (pre suffix : ByteArray) :
    scanMembers fuel
        { data := pre ++ (encodeMembers list ++ (Vlq.encodeUInt32 0 ++ suffix)), offset := pre.size } =
      .ok ({ data := pre ++ (encodeMembers list ++ (Vlq.encodeUInt32 0 ++ suffix)),
             offset := pre.size + (encodeMembers list).size },
           { data := pre ++ (encodeMembers list ++ (Vlq.encodeUInt32 0 ++ suffix)),
             offset := pre.size + (encodeMembers list).size + (Vlq.encodeUInt32 0).size }) := by
  induction list generalizing pre fuel with
  | nil =>
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hfuel; omega⟩
    simp only [encodeMembers, ByteArray.empty_append]
    unfold scanMembers
    rw [Vlq.decodeUInt32_encodeUInt32]
    simp [bind, Except.bind, pure, Except.pure]
  | cons member rest ih =>
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hfuel; omega⟩
    obtain ⟨hkey, hroot, hsize⟩ := hfit member (List.mem_cons_self ..)
    have hrest : ∀ m ∈ rest, m.Fits := fun m hm => hfit m (List.mem_cons_of_mem _ hm)
    have rk := Vlq.decodeUInt32_encodeUInt32 member.key pre
      (member.encodeValue ++ (encodeMembers rest ++ (Vlq.encodeUInt32 0 ++ suffix)))
    have rv := decodeMemberValue_encodeValue member hroot hsize (pre ++ Vlq.encodeUInt32 member.key)
      (encodeMembers rest ++ (Vlq.encodeUInt32 0 ++ suffix))
    have ri := ih hrest fuel (by simp at hfuel; omega)
      (pre ++ Vlq.encodeUInt32 member.key ++ member.encodeValue)
    simp only [ByteArray.append_assoc, ByteArray.size_append] at rv ri
    simp only [encodeMembers, BlobMember.encode, ByteArray.append_assoc]
    unfold scanMembers
    rw [rk]
    simp only [bind, Except.bind, hkey, ite_false]
    rw [rv]
    simp only
    simp only [Nat.add_assoc] at ri ⊢
    rw [ri]
    simp only [ByteArray.size_append, Nat.add_assoc]

theorem decodeBlobBody_encodeBody (value : PValue) (hblob : value.datatype = DataType.blob)
    (hfit : value.LengthsFit) (pre suffix : ByteArray) :
    decodeBlobBody { data := pre ++ (value.encodeBody ++ suffix), offset := pre.size } =
      .ok (value,
        { data := pre ++ (value.encodeBody ++ suffix),
          offset := pre.size + value.encodeBody.size }) := by
  cases value
  case blob root data =>
    obtain ⟨hroot, hsize⟩ := hfit
    simp only [PValue.encodeBody]
    unfold decodeBlobBody
    rw [ByteArray.append_assoc, Vlq.decodeUInt32_encodeUInt32]
    simp only [bind, Except.bind, hroot, ite_true]
    have h := decodeBytes_encodeBytes data (pre ++ Vlq.encodeUInt32 root) suffix hsize
    simp only [ByteArray.append_assoc, ByteArray.size_append] at h
    rw [h]
    simp only [pure, Except.pure, ByteArray.size_append, Nat.add_assoc]
  case typedBlob root header flags data =>
    obtain ⟨hroot, hflags, hsize⟩ := hfit
    have hnot : ¬ root ≤ 1 := by
      intro h; have := UInt32.le_iff_toNat_le.mp h
      have := UInt32.le_iff_toNat_le.mp hroot; simp at *; omega
    have r1 := Cursor.readUInt64BE_append_uint64BE (pre ++ Vlq.encodeUInt32 root)
      (Vlq.encodeUInt32 flags ++ (encodeBytes data ++ suffix)) header
    have r2 := Vlq.decodeUInt32_encodeUInt32 flags (pre ++ Vlq.encodeUInt32 root ++ uint64BE header)
      (encodeBytes data ++ suffix)
    have r3 := decodeBytes_encodeBytes data
      (pre ++ Vlq.encodeUInt32 root ++ uint64BE header ++ Vlq.encodeUInt32 flags) suffix hsize
    simp only [ByteArray.append_assoc, ByteArray.size_append, uint64BE_size, Nat.add_assoc] at r1 r2 r3
    simp only [PValue.encodeBody, ByteArray.append_assoc]
    unfold decodeBlobBody
    rw [Vlq.decodeUInt32_encodeUInt32]
    simp only [bind, Except.bind, hnot, ite_false]
    rw [r1]
    simp only
    rw [r2]
    have hflags0 : ¬ flags = 0 := by
      rcases hflags with h | h | h <;> (subst h; decide)
    simp only [hflags0, hflags, ite_true, ite_false]
    rw [r3]
    simp only [pure, Except.pure, ByteArray.size_append, uint64BE_size]
  case typedBlobMembers root header members =>
    obtain ⟨hroot, list, rfl, hlist⟩ := hfit
    have hnot : ¬ root ≤ 1 := by
      intro h; have := UInt32.le_iff_toNat_le.mp h
      have := UInt32.le_iff_toNat_le.mp hroot; simp at *; omega
    have r1 := Cursor.readUInt64BE_append_uint64BE (pre ++ Vlq.encodeUInt32 root)
      (Vlq.encodeUInt32 0 ++ (encodeMembers list ++ (Vlq.encodeUInt32 0 ++ suffix))) header
    have r2 := Vlq.decodeUInt32_encodeUInt32 0 (pre ++ Vlq.encodeUInt32 root ++ uint64BE header)
      (encodeMembers list ++ (Vlq.encodeUInt32 0 ++ suffix))
    have hlen := encodeMembers_length_le list
    have r3 := scanMembers_encode list hlist
      (pre ++ Vlq.encodeUInt32 root ++ uint64BE header ++ Vlq.encodeUInt32 0 ++
        (encodeMembers list ++ (Vlq.encodeUInt32 0 ++ suffix))).size
      (by simp only [ByteArray.size_append]; have := (Vlq.encodeUInt32_size 0).1; omega)
      (pre ++ Vlq.encodeUInt32 root ++ uint64BE header ++ Vlq.encodeUInt32 0) suffix
    have hx := extract_middle (pre ++ Vlq.encodeUInt32 root ++ uint64BE header ++ Vlq.encodeUInt32 0)
      (encodeMembers list) (Vlq.encodeUInt32 0 ++ suffix)
    simp only [ByteArray.append_assoc, ByteArray.size_append, uint64BE_size, Nat.add_assoc] at r1 r2 r3 hx
    simp only [PValue.encodeBody, ByteArray.append_assoc]
    unfold decodeBlobBody
    rw [Vlq.decodeUInt32_encodeUInt32]
    simp only [bind, Except.bind, hnot, ite_false]
    rw [r1]
    simp only
    rw [r2]
    simp only [ite_true, ByteArray.size_append, uint64BE_size]
    rw [r3]
    simp only [hx, pure, Except.pure]
  all_goals simp [PValue.datatype, DataType.blob, DataType.null, DataType.bool, DataType.usint,
    DataType.uint, DataType.udint, DataType.ulint, DataType.sint, DataType.int, DataType.dint,
    DataType.lint, DataType.byte, DataType.word, DataType.dword, DataType.lword, DataType.real,
    DataType.lreal, DataType.timestamp, DataType.timespan, DataType.rid, DataType.aid,
    DataType.wstring] at hblob

/-- Decoding the value bytes of any scalar value, after its datatype byte and inside
    arbitrary surrounding bytes, returns the value and consumes exactly its bytes. -/
theorem decodePValueBody_encodeBody (value : PValue) (hfit : value.LengthsFit)
    (pre suffix : ByteArray) :
    decodePValueBody value.datatype
        { data := pre ++ (value.encodeBody ++ suffix), offset := pre.size } =
      .ok (value,
        { data := pre ++ (value.encodeBody ++ suffix),
          offset := pre.size + value.encodeBody.size }) := by
  cases value <;>
    simp only [PValue.datatype, PValue.encodeBody, decodePValueBody, DataType.null,
      DataType.bool, DataType.usint, DataType.uint, DataType.udint, DataType.ulint,
      DataType.sint, DataType.int, DataType.dint, DataType.lint, DataType.byte, DataType.word,
      DataType.dword, DataType.lword, DataType.real, DataType.lreal, DataType.timestamp,
      DataType.timespan, DataType.rid, DataType.aid, DataType.blob, DataType.wstring]
  all_goals simp (config := { decide := true }) only [ite_true, ite_false]
  case blob root data =>
    exact decodeBlobBody_encodeBody (.blob root data) rfl hfit pre suffix
  case typedBlob root header flags data =>
    exact decodeBlobBody_encodeBody (.typedBlob root header flags data) rfl hfit pre suffix
  case typedBlobMembers root header members =>
    exact decodeBlobBody_encodeBody (.typedBlobMembers root header members) rfl hfit pre suffix
  case wstring utf8 =>
    simp only [PValue.LengthsFit] at hfit
    rw [decodeBytes_encodeBytes _ _ _ hfit]
    rfl
  all_goals try first
    | rfl
    | (rw [Cursor.readUInt8_append_byte]; rfl)
    | (rw [Cursor.readUInt16BE_append_uint16BE]; rfl)
    | (rw [Cursor.readUInt32BE_append_uint32BE]; rfl)
    | (rw [Cursor.readUInt64BE_append_uint64BE]; rfl)
    | (rw [Vlq.decodeUInt32_encodeUInt32]; rfl)
    | (rw [Vlq.decodeUInt64_encodeUInt64]; rfl)
    | (rw [Vlq.decodeInt32_encodeInt32]; rfl)
    | (rw [Vlq.decodeInt64_encodeInt64]; rfl)

/-- Decoding the encoding of any scalar PValue, inside arbitrary surrounding bytes,
    returns the value and consumes exactly its encoding. -/
theorem decodePValue_encode (value : PValue) (hfit : value.LengthsFit) (pre suffix : ByteArray) :
    decodePValue { data := pre ++ (value.encode ++ suffix), offset := pre.size } =
      .ok (value,
        { data := pre ++ (value.encode ++ suffix),
          offset := pre.size + value.encode.size }) := by
  have hshape : value.encode ++ suffix =
      bytes #[0x00] ++ (bytes #[value.datatype] ++ (value.encodeBody ++ suffix)) := by
    simp only [PValue.encode, ← ByteArray.append_assoc]
    rfl
  have r0 := Cursor.readUInt8_append_byte pre
    (bytes #[value.datatype] ++ (value.encodeBody ++ suffix)) 0x00
  have r1 := Cursor.readUInt8_append_byte (pre ++ bytes #[0x00])
    (value.encodeBody ++ suffix) value.datatype
  have r2 := decodePValueBody_encodeBody value hfit (pre ++ bytes #[0x00] ++ bytes #[value.datatype])
    suffix
  simp only [ByteArray.append_assoc, ByteArray.size_append, bytes_size, List.size_toArray,
    List.length_cons, List.length_nil] at r1 r2
  rw [hshape]
  unfold decodePValue
  rw [r0]
  simp only [bind, Except.bind, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ite_false]
  rw [r1]
  simp only
  rw [show pre.size + (0 + 1) + 1 = pre.size + (0 + 1 + (0 + 1)) by omega, r2]
  have hsize : value.encode.size = 2 + value.encodeBody.size := by
    simp [PValue.encode]
  rw [hsize]
  congr 2
  simp only [Cursor.mk.injEq, true_and]
  omega

/-! ## Canonical form

The decoder accepts the flags byte `0x00` or `0x80` (FW V1.8, see `decodePValue`) and keeps every fixed-width field,
REAL and LREAL included, as raw bits. Its only freedom is the VLQ fields: the integers
`udint`, `aid`, `ulint`, `dint`, `lint` and `timespan`, the BLOB root, and the BLOB and
WSTRING lengths. Each of those may be any form its VLQ canonical theorem allows. -/

/-- The member bytes the decoder accepts: members, each a key other than 0 and a plain BLOB
    value with flags byte `0x00`, every VLQ field in any accepted form. -/
inductive MembersForm : ByteArray → Prop
  | nil (input : ByteArray) : input.size = 0 → MembersForm input
  | cons (key root : UInt32) (keyBytes rootBytes lengthBytes data rest : ByteArray) :
      Vlq.UInt32Form key keyBytes → key ≠ 0 → Vlq.UInt32Form root rootBytes → root ≤ 1 →
      Vlq.UInt32Form (UInt32.ofNat data.size) lengthBytes → data.size < 2 ^ 32 →
      MembersForm rest →
      MembersForm (keyBytes ++ (bytes #[0x00, DataType.blob] ++ (rootBytes ++ (lengthBytes ++ data))) ++ rest)

/-- The value bytes the decoder accepts for a value: the encoder's bytes, except that
    each VLQ field may take any accepted VLQ form. -/
def PValue.BodyForm : PValue → ByteArray → Prop
  | .udint value, input => Vlq.UInt32Form value input
  | .aid value, input => Vlq.UInt32Form value input
  | .ulint value, input => Vlq.UInt64Form value input
  | .dint value, input => Vlq.Int32Form value input
  | .lint value, input => Vlq.Int64Form value input
  | .timespan value, input => Vlq.Int64Form value input
  | .blob root data, input => ∃ rootBytes lengthBytes, input = rootBytes ++ lengthBytes ++ data ∧
      Vlq.UInt32Form root rootBytes ∧ Vlq.UInt32Form (UInt32.ofNat data.size) lengthBytes ∧
      data.size < 2 ^ 32 ∧ root ≤ 1
  | .typedBlob root header flags data, input =>
    ∃ rootBytes flagBytes lengthBytes,
      input = rootBytes ++ uint64BE header ++ flagBytes ++ lengthBytes ++ data ∧
      Vlq.UInt32Form root rootBytes ∧ Vlq.UInt32Form flags flagBytes ∧
      Vlq.UInt32Form (UInt32.ofNat data.size) lengthBytes ∧ data.size < 2 ^ 32 ∧
      2 ≤ root ∧ TypedBlobFlags flags
  | .typedBlobMembers root header members, input =>
    ∃ rootBytes flagBytes endBytes,
      input = rootBytes ++ uint64BE header ++ flagBytes ++ members ++ endBytes ∧
      Vlq.UInt32Form root rootBytes ∧ Vlq.UInt32Form 0 flagBytes ∧ MembersForm members ∧
      Vlq.UInt32Form 0 endBytes ∧ 2 ≤ root
  | .wstring utf8, input => ∃ lengthBytes, input = lengthBytes ++ utf8 ∧
      Vlq.UInt32Form (UInt32.ofNat utf8.size) lengthBytes ∧ utf8.size < 2 ^ 32
  | value, input => input = value.encodeBody

/-- Canonical form of a length-prefixed byte string: any accepted VLQ form of the
    length, then exactly that many bytes. -/
theorem decodeBytes_canonical (cursor next : Cursor) (data : ByteArray)
    (h : decodeBytes cursor = .ok (data, next)) :
    next.data = cursor.data ∧ cursor.offset ≤ next.offset ∧
      ∃ lengthBytes, cursor.data.extract cursor.offset next.offset = lengthBytes ++ data ∧
        Vlq.UInt32Form (UInt32.ofNat data.size) lengthBytes ∧ data.size < 2 ^ 32 := by
  simp only [decodeBytes, bind, Except.bind] at h
  split at h
  · contradiction
  · rename_i read result hread
    obtain ⟨hd1, hle1, hform⟩ := Vlq.decodeUInt32_form _ _ _ hread
    have hsize := readBytes_size _ _ _ _ h
    obtain ⟨hp, hn⟩ := readBytes_extract _ _ _ _ h
    have hlen : UInt32.ofNat data.size = result.fst := by
      rw [hsize, UInt32.ofNat_toNat]
    refine ⟨by rw [hn]; exact hd1, by rw [hn]; simp; omega,
      cursor.data.extract cursor.offset result.snd.offset, ?_, by rw [hlen]; exact hform,
      by rw [hsize]; exact result.fst.toNat_lt⟩
    rw [hp, hn, hd1]
    simp only
    rw [ByteArray.extract_append_extract_of_le _ hle1 (by omega)]

theorem decodeMemberValue_canonical (cursor next : Cursor) (h : decodeMemberValue cursor = .ok next) :
    next.data = cursor.data ∧ cursor.offset ≤ next.offset ∧
      ∃ root rootBytes lengthBytes data,
        cursor.data.extract cursor.offset next.offset =
          bytes #[0x00, DataType.blob] ++ (rootBytes ++ (lengthBytes ++ data)) ∧
        Vlq.UInt32Form root rootBytes ∧ root ≤ 1 ∧
        Vlq.UInt32Form (UInt32.ofNat data.size) lengthBytes ∧ data.size < 2 ^ 32 := by
  simp only [decodeMemberValue, bind, Except.bind] at h
  split at h
  · contradiction
  · rename_i _ r1 h1
    obtain ⟨-, hx1, hn1⟩ := readUInt8_extract _ _ _ h1
    split at h
    · rename_i hflags
      split at h
      · contradiction
      · rename_i _ r2 h2
        rw [hn1] at h2
        obtain ⟨-, hx2, hn2⟩ := readUInt8_extract _ _ _ h2
        split at h
        · rename_i hdt
          split at h
          · contradiction
          · rename_i _ r3 h3
            rw [hn2] at h3
            obtain ⟨hd3, hle3, hf3⟩ := Vlq.decodeUInt32_form _ _ _ h3
            split at h
            · rename_i hroot
              split at h
              · contradiction
              · rename_i _ r4 h4
                simp only [pure, Except.pure, Except.ok.injEq] at h
                subst h
                obtain ⟨hd4, hle4, lengthBytes, hx4, hf4, hs4⟩ := decodeBytes_canonical _ _ _ h4
                simp only at hd3 hle3 hf3 hx2
                rw [hd3] at hx4
                refine ⟨by rw [hd4, hd3], by omega, r3.fst, _, lengthBytes, r4.fst, ?_, hf3, hroot, hf4, hs4⟩
                rw [bytes_pair, ← hflags, ← hdt, hx1, hx2, ← hx4,
                  ByteArray.extract_append_extract_of_le _ hle3 hle4,
                  ByteArray.extract_append_extract_of_le _ (by omega) (by omega),
                  ByteArray.extract_append_extract_of_le _ (by omega) (by omega)]
            · simp [throw, throwThe, MonadExceptOf.throw] at h
        · simp [throw, throwThe, MonadExceptOf.throw] at h
    · simp [throw, throwThe, MonadExceptOf.throw] at h

/-- Canonical form of the members of a type-safe BLOB with flags 0: accepted member bytes,
    then the key 0 in an accepted form. -/
theorem scanMembers_canonical (fuel : Nat) (cursor stop next : Cursor)
    (h : scanMembers fuel cursor = .ok (stop, next)) :
    stop.data = cursor.data ∧ next.data = cursor.data ∧ cursor.offset ≤ stop.offset ∧
      stop.offset ≤ next.offset ∧
      MembersForm (cursor.data.extract cursor.offset stop.offset) ∧
      Vlq.UInt32Form 0 (cursor.data.extract stop.offset next.offset) := by
  induction fuel generalizing cursor with
  | zero => simp [scanMembers, throw, throwThe, MonadExceptOf.throw] at h
  | succ fuel ih =>
    simp only [scanMembers, bind, Except.bind] at h
    split at h
    · contradiction
    · rename_i _ r1 h1
      obtain ⟨hd1, hle1, hf1⟩ := Vlq.decodeUInt32_form _ _ _ h1
      split at h
      · rename_i hkey
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨rfl, hd1, Nat.le_refl _, hle1, .nil _ (by simp), ?_⟩
        rw [← hkey]; exact hf1
      · rename_i hkey
        split at h
        · contradiction
        · rename_i _ r2 h2
          obtain ⟨hd2, hle2, root, rootBytes, lengthBytes, data, hx2, hfr, hroot, hfl, hs⟩ :=
            decodeMemberValue_canonical _ _ h2
          obtain ⟨hd3, hn3, hle3, hle4, hm, hz⟩ := ih _ h
          rw [hd2, hd1] at hd3 hn3 hm hz
          rw [hd1] at hx2
          refine ⟨hd3, hn3, by omega, hle4, ?_, hz⟩
          rw [← ByteArray.extract_append_extract_of_le _ hle1 (Nat.le_trans hle2 hle3),
            ← ByteArray.extract_append_extract_of_le _ hle2 hle3, hx2, ← ByteArray.append_assoc]
          exact .cons _ _ _ _ _ _ _ hf1 hkey hfr hroot hfl hs hm

/-- Canonical form of a BLOB body: a plain BLOB for root ids 0 and 1, a type-safe one with
    accepted flags otherwise. -/
theorem decodeBlobBody_canonical (cursor next : Cursor) (value : PValue)
    (h : decodeBlobBody cursor = .ok (value, next)) :
    next.data = cursor.data ∧ cursor.offset ≤ next.offset ∧ value.datatype = DataType.blob ∧
      value.BodyForm (cursor.data.extract cursor.offset next.offset) := by
  simp only [decodeBlobBody, bind, Except.bind] at h
  split at h
  · contradiction
  · rename_i _ r1 h1
    obtain ⟨hd1, hle1, hf1⟩ := Vlq.decodeUInt32_form _ _ _ h1
    by_cases hroot : r1.fst ≤ 1
    · simp only [hroot, ite_true] at h
      split at h
      · contradiction
      · rename_i _ r2 h2
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hd2, hle2, lengthBytes, hx, hf2, hs⟩ := decodeBytes_canonical _ _ _ h2
        rw [hd1] at hx
        refine ⟨by rw [hd2, hd1], by omega, rfl,
          cursor.data.extract cursor.offset r1.snd.offset, lengthBytes, ?_, hf1, hf2, hs, hroot⟩
        rw [← ByteArray.extract_append_extract_of_le _ hle1 hle2, hx, ByteArray.append_assoc]
    · simp only [hroot, ite_false] at h
      split at h
      · contradiction
      · rename_i _ r2 h2
        obtain ⟨-, hx2, hn2⟩ := readUInt64BE_value _ _ _ h2
        split at h
        · contradiction
        · rename_i _ r3 h3
          rw [hn2] at h3
          obtain ⟨hd3, hle3, hf3⟩ := Vlq.decodeUInt32_form _ _ _ h3
          have hroot' : 2 ≤ r1.fst := by
            simp only [UInt32.le_iff_toNat_le, UInt32.toNat_ofNat, Nat.not_le] at hroot ⊢
            omega
          split at h
          · rename_i hzero
            split at h
            · contradiction
            · rename_i _ r4 h4
              simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              obtain ⟨hd4, hn4, hle4, hle5, hm, hz⟩ := scanMembers_canonical _ _ _ _ h4
              simp only at hd3 hle3 hf3
              rw [hd3, hd1] at hd4 hn4 hm hz
              rw [hd1] at hf3 hx2
              refine ⟨by rw [hn4], by omega, rfl,
                cursor.data.extract cursor.offset r1.snd.offset,
                cursor.data.extract (r1.snd.offset + 8) r3.snd.offset,
                cursor.data.extract r4.fst.offset r4.snd.offset, ?_, hf1, by rw [← hzero]; exact hf3,
                by rw [hd3, hd1]; exact hm, hz, hroot'⟩
              rw [hd3, hd1, hx2,
                ByteArray.extract_append_extract_of_le _ hle1 (by omega),
                ByteArray.extract_append_extract_of_le _ (by omega) hle3,
                ByteArray.extract_append_extract_of_le _ (by omega) hle4,
                ByteArray.extract_append_extract_of_le _ (by omega) hle5]
          split at h
          · rename_i hflags
            split at h
            · contradiction
            · rename_i _ r4 h4
              simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              obtain ⟨hd4, hle4, lengthBytes, hx, hf4, hs⟩ := decodeBytes_canonical _ _ _ h4
              simp only at hd3 hle3 hf3
              rw [hd3, hd1] at hx
              rw [hd1] at hf3 hx2
              refine ⟨by rw [hd4, hd3, hd1], by omega, rfl,
                cursor.data.extract cursor.offset r1.snd.offset,
                cursor.data.extract (r1.snd.offset + 8) r3.snd.offset, lengthBytes, ?_,
                hf1, hf3, hf4, hs, hroot', hflags⟩
              rw [hx2, ByteArray.append_assoc (b := lengthBytes), ← hx,
                ByteArray.extract_append_extract_of_le _ hle1 (by omega),
                ByteArray.extract_append_extract_of_le _ (by omega) hle3,
                ByteArray.extract_append_extract_of_le _ (by omega) hle4]
          · simp [throw, throwThe, MonadExceptOf.throw] at h

/-- Canonical form of a PValue body: the decoder reads exactly the bytes of the
    datatype it was given, in a form `PValue.BodyForm` allows. -/
theorem decodePValueBody_canonical (datatype : UInt8) (cursor next : Cursor) (value : PValue)
    (h : decodePValueBody datatype cursor = .ok (value, next)) :
    next.data = cursor.data ∧ cursor.offset ≤ next.offset ∧ value.datatype = datatype ∧
      value.BodyForm (cursor.data.extract cursor.offset next.offset) := by
  unfold decodePValueBody at h
  repeat' (refine Or.elim (ite_eq_cases h) (fun hh => ?_) (fun hh => ?_) <;>
    (clear h; first | (obtain ⟨hc, h⟩ := hh; subst hc) | obtain ⟨-, h⟩ := hh))
  all_goals first
    | (obtain ⟨⟨v, c⟩, he, hf⟩ := Except.map_eq_ok h
       simp only [Prod.mk.injEq] at hf
       obtain ⟨rfl, rfl⟩ := hf
       first
         | (with_reducible (obtain ⟨-, hx, rfl⟩ := readUInt8_extract _ _ _ he)
            exact ⟨rfl, by simp, rfl, hx.symm⟩)
         | (with_reducible (obtain ⟨-, hx, rfl⟩ := readUInt16BE_extract _ _ _ he)
            exact ⟨rfl, by simp, rfl, hx.symm⟩)
         | (with_reducible (obtain ⟨-, hx, rfl⟩ := readUInt32BE_value _ _ _ he)
            exact ⟨rfl, by simp, rfl, hx.symm⟩)
         | (with_reducible (obtain ⟨-, hx, rfl⟩ := readUInt64BE_value _ _ _ he)
            exact ⟨rfl, by simp, rfl, hx.symm⟩)
         | (with_reducible (obtain ⟨hd, hle, hf⟩ := Vlq.decodeUInt32_form _ _ _ he)
            exact ⟨hd, hle, rfl, hf⟩)
         | (with_reducible (obtain ⟨hd, hle, hf⟩ := Vlq.decodeUInt64_form _ _ _ he)
            exact ⟨hd, hle, rfl, hf⟩)
         | (with_reducible (obtain ⟨hd, hle, hf⟩ := Vlq.decodeInt32_form _ _ _ he)
            exact ⟨hd, hle, rfl, hf⟩)
         | (with_reducible (obtain ⟨hd, hle, hf⟩ := Vlq.decodeInt64_form _ _ _ he)
            exact ⟨hd, hle, rfl, hf⟩)
         | (with_reducible (obtain ⟨hd, hle, lengthBytes, hx, hf, hs⟩ := decodeBytes_canonical _ _ _ he)
            exact ⟨hd, hle, rfl, lengthBytes, hx, hf, hs⟩))
    | (simp only [bind, Except.bind, pure, Except.pure] at h
       split at h
       · contradiction
       · rename_i read1 r1 hr1
         split at h
         · contradiction
         · rename_i read2 r2 hr2
           simp only [Except.ok.injEq, Prod.mk.injEq] at h
           obtain ⟨rfl, rfl⟩ := h
           obtain ⟨hd1, hle1, hf1⟩ := Vlq.decodeUInt32_form _ _ _ hr1
           obtain ⟨hd2, hle2, lengthBytes, hx, hf2, hs⟩ := decodeBytes_canonical _ _ _ hr2
           rw [hd1] at hx
           refine ⟨by rw [hd2, hd1], by omega, rfl,
             cursor.data.extract cursor.offset r1.snd.offset, lengthBytes, ?_, hf1, hf2, hs⟩
           rw [← ByteArray.extract_append_extract_of_le _ hle1 hle2, hx, ByteArray.append_assoc])
    | (simp only [Except.ok.injEq, Prod.mk.injEq] at h
       obtain ⟨rfl, rfl⟩ := h
       refine ⟨rfl, Nat.le_refl _, rfl, ?_⟩
       show _ = ByteArray.empty
       apply ByteArray.ext
       simp)
    | exact decodeBlobBody_canonical _ _ _ h
    | contradiction

/-- Canonical form of a PValue: a zero flags byte, the datatype byte of the decoded
    value, and its value bytes in a form `PValue.BodyForm` allows. Nothing else. -/
theorem decodePValue_canonical (cursor next : Cursor) (value : PValue)
    (h : decodePValue cursor = .ok (value, next)) :
    next.data = cursor.data ∧ cursor.offset ≤ next.offset ∧
      ∃ flags body, (flags = 0x00 ∨ flags = 0x80) ∧
        cursor.data.extract cursor.offset next.offset =
          bytes #[flags, value.datatype] ++ body ∧ value.BodyForm body := by
  simp only [decodePValue, bind, Except.bind] at h
  split at h
  · contradiction
  · rename_i read1 r1 hr1
    split at h
    · simp [throw, throwThe, MonadExceptOf.throw] at h
    · rename_i hflags
      split at h
      · contradiction
      · rename_i read2 r2 hr2
        obtain ⟨-, hx1, hn1⟩ := readUInt8_extract _ _ _ hr1
        rw [hn1] at hr2
        obtain ⟨-, hx2, hn2⟩ := readUInt8_extract _ _ _ hr2
        obtain ⟨hd, hle, hdt, hbody⟩ := decodePValueBody_canonical _ _ _ _ h
        rw [hn2] at hd hle hbody
        simp only at hd hle hbody hx2
        have hflag : r1.fst = 0x00 ∨ r1.fst = 0x80 := by
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, not_and, Decidable.not_not] at hflags
          by_cases h0 : r1.fst = 0x00
          · exact .inl h0
          · exact .inr (hflags h0)
        refine ⟨hd, by omega, r1.fst, cursor.data.extract (cursor.offset + 1 + 1) next.offset, hflag, ?_, hbody⟩
        rw [bytes_pair, hdt, hx1, hx2,
          ByteArray.extract_append_extract_of_le _ (by omega) (by omega),
          ByteArray.extract_append_extract_of_le _ (by omega) hle]

theorem membersForm_encodeMembers (list : List BlobMember) (hfit : ∀ member ∈ list, member.Fits) :
    MembersForm (encodeMembers list) := by
  induction list with
  | nil => exact .nil _ (by simp [encodeMembers])
  | cons member rest ih =>
    obtain ⟨hkey, hroot, hsize⟩ := hfit member (List.mem_cons_self ..)
    have := MembersForm.cons member.key member.root (Vlq.encodeUInt32 member.key)
      (Vlq.encodeUInt32 member.root) (Vlq.encodeUInt32 (UInt32.ofNat member.data.size)) member.data
      (encodeMembers rest) (Vlq.uint32Form_encode _) hkey (Vlq.uint32Form_encode _) hroot
      (Vlq.uint32Form_encode _) hsize (ih fun m hm => hfit m (List.mem_cons_of_mem _ hm))
    simpa [encodeMembers, BlobMember.encode, BlobMember.encodeValue, encodeBytes,
      ByteArray.append_assoc] using this

/-- The encoder's own bytes are one of the accepted forms, so `BodyForm` describes
    what the encoder writes as well as what the decoder reads. -/
theorem PValue.bodyForm_encodeBody (value : PValue) (hfit : value.LengthsFit) :
    value.BodyForm value.encodeBody := by
  cases value with
  | udint v => exact Vlq.uint32Form_encode v
  | aid v => exact Vlq.uint32Form_encode v
  | ulint v => exact Vlq.uint64Form_encode v
  | dint v => exact Vlq.int32Form_encode v
  | lint v => exact Vlq.int64Form_encode v
  | timespan v => exact Vlq.int64Form_encode v
  | blob root data =>
    exact ⟨Vlq.encodeUInt32 root, Vlq.encodeUInt32 (UInt32.ofNat data.size),
      by simp [PValue.encodeBody, encodeBytes, ByteArray.append_assoc],
      Vlq.uint32Form_encode root, Vlq.uint32Form_encode _, hfit.2, hfit.1⟩
  | typedBlob root header flags data =>
    exact ⟨Vlq.encodeUInt32 root, Vlq.encodeUInt32 flags, Vlq.encodeUInt32 (UInt32.ofNat data.size),
      by simp [PValue.encodeBody, encodeBytes, ByteArray.append_assoc],
      Vlq.uint32Form_encode root, Vlq.uint32Form_encode flags, Vlq.uint32Form_encode _,
      hfit.2.2, hfit.1, hfit.2.1⟩
  | typedBlobMembers root header members =>
    obtain ⟨hroot, list, rfl, hlist⟩ := hfit
    exact ⟨Vlq.encodeUInt32 root, Vlq.encodeUInt32 0, Vlq.encodeUInt32 0, rfl,
      Vlq.uint32Form_encode root, Vlq.uint32Form_encode 0, membersForm_encodeMembers list hlist,
      Vlq.uint32Form_encode 0, hroot⟩
  | wstring utf8 =>
    exact ⟨Vlq.encodeUInt32 (UInt32.ofNat utf8.size), by simp [PValue.encodeBody, encodeBytes],
      Vlq.uint32Form_encode _, hfit⟩
  | _ => rfl

end LeanS7CommPlus
