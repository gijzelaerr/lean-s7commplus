import LeanS7.Binary
import LeanS7CommPlus.Reads

/-!
# Type-information lists

The EXPLORE reply of the type-information container (object 537, as s7commplus
`browse()` requests it) describes every data type of the controller. Besides the
attributes the object tree already reads, each type object carries two lists, following
s7commplus `typeinfo.py` (`parse_vartype_list`, `parse_varname_list`):

- a **vartype list** (element `0xAB`): one entry per member, with its LID, symbol CRC,
  software datatype, attribute flags, bit-offset flags and a POffsetInfoType whose
  layout the attribute flags select;
- a **varname list** (element `0xAC`): the members' names in the same order.

Both are **blocked lists**: blocks that each start with a big-endian 16-bit byte
length, then a block of length 0 that ends the list. The first block of a vartype list
starts with a 4-byte FirstId inside its length. Controllers split long lists over
several blocks.

The fixed-width fields are kept as raw bytes, with accessors for the values, so both
decoders are strict: the bytes they consume are exactly the encoding of the value they
return (`decodeVartypeList_canonical`, `decodeVarnameList_canonical`). Where s7commplus
is lenient, these decoders refuse: an element must end exactly at its block's end, and
the byte after a name must be zero. Names are kept as bytes; s7commplus decodes them as
UTF-8 with replacement characters.
-/

namespace LeanS7CommPlus

open LeanS7

/-! ## Element codecs -/

/-- An element codec for a blocked list: a decoder that reads exactly the encoder's
    bytes, every encoding non-empty. -/
structure ElementCodec (α : Type) where
  encode : α → ByteArray
  decode : Cursor → Except DecodeError (α × Cursor)
  Fits : α → Prop
  nonempty : ∀ a, Fits a → 0 < (encode a).size
  decode_encode : ∀ a, Fits a → ∀ pre suffix : ByteArray,
    decode { data := pre ++ (encode a ++ suffix), offset := pre.size } =
      .ok (a, { data := pre ++ (encode a ++ suffix), offset := pre.size + (encode a).size })
  canonical : ∀ cursor next a, decode cursor = .ok (a, next) →
    next.data = cursor.data ∧ cursor.offset + (encode a).size = next.offset ∧
      cursor.data.extract cursor.offset next.offset = encode a ∧ Fits a

def encodeAll {α : Type} (encode : α → ByteArray) : List α → ByteArray
  | [] => ByteArray.empty
  | a :: rest => encode a ++ encodeAll encode rest

/-- Decode elements until the cursor reaches the end of its data. -/
def decodeUntilEnd {α : Type} (codec : ElementCodec α) : Nat → Cursor → Except DecodeError (List α)
  | 0, cursor =>
    if cursor.data.size ≤ cursor.offset then .ok []
    else .error (.invalidField cursor.offset "too many list elements")
  | fuel + 1, cursor =>
    if cursor.data.size ≤ cursor.offset then .ok []
    else do
      let (a, cursor) ← codec.decode cursor
      let rest ← decodeUntilEnd codec fuel cursor
      pure (a :: rest)

/-! ## Blocked lists -/

/-- A blocked list: the first block's prefix (the FirstId of a vartype list, empty for a
    varname list) and the elements of each block. -/
structure Blocked (α : Type) where
  firstPrefix : ByteArray
  blocks : List (List α)
  deriving BEq

/-- A block: its big-endian 16-bit length, then its bytes. -/
def encodeBlock (body : ByteArray) : ByteArray :=
  uint16BE (UInt16.ofNat body.size) ++ body

def encodeLaterBlocks {α : Type} (encode : α → ByteArray) : List (List α) → ByteArray
  | [] => uint16BE 0
  | block :: rest => encodeBlock (encodeAll encode block) ++ encodeLaterBlocks encode rest

def Blocked.encode {α : Type} (encode : α → ByteArray) (list : Blocked α) : ByteArray :=
  match list.blocks with
  | [] => uint16BE 0
  | first :: rest =>
    encodeBlock (list.firstPrefix ++ encodeAll encode first) ++ encodeLaterBlocks encode rest

/-- The blocks after the first, up to the zero-length block. -/
def decodeLaterBlocks {α : Type} (codec : ElementCodec α) :
    Nat → Cursor → Except DecodeError (List (List α) × Cursor)
  | 0, cursor => .error (.invalidField cursor.offset "too many list blocks")
  | fuel + 1, cursor => do
    let (length, cursor) ← cursor.readUInt16BE
    if length = 0 then pure ([], cursor)
    else do
      let (body, cursor) ← cursor.readBytes length.toNat
      let elements ← decodeUntilEnd codec body.size { data := body, offset := 0 }
      let (rest, cursor) ← decodeLaterBlocks codec fuel cursor
      pure (elements :: rest, cursor)

/-- A blocked list whose first block starts with `prefixSize` bytes. -/
def decodeBlocked {α : Type} (codec : ElementCodec α) (prefixSize : Nat) (cursor : Cursor) :
    Except DecodeError (Blocked α × Cursor) := do
  let (length, cursor) ← cursor.readUInt16BE
  if length = 0 then pure ({ firstPrefix := ByteArray.empty, blocks := [] }, cursor)
  else do
    let (body, cursor) ← cursor.readBytes length.toNat
    if body.size < prefixSize then
      throw (.invalidField cursor.offset "list block shorter than its prefix")
    let first ← decodeUntilEnd codec body.size { data := body, offset := prefixSize }
    let (rest, cursor) ← decodeLaterBlocks codec cursor.remaining cursor
    pure ({ firstPrefix := body.extract 0 prefixSize, blocks := first :: rest }, cursor)

/-- What the encoder needs to be decoded back: elements that fit, a first prefix of the
    given size (none without blocks), block lengths below 2¹⁶ and above 0. -/
def Blocked.Fits {α : Type} (codec : ElementCodec α) (prefixSize : Nat) (list : Blocked α) : Prop :=
  match list.blocks with
  | [] => list.firstPrefix = ByteArray.empty
  | first :: rest =>
    list.firstPrefix.size = prefixSize ∧ (∀ a ∈ first, codec.Fits a) ∧
      0 < (list.firstPrefix ++ encodeAll codec.encode first).size ∧
      (list.firstPrefix ++ encodeAll codec.encode first).size < 2 ^ 16 ∧
      ∀ block ∈ rest, block ≠ [] ∧ (∀ a ∈ block, codec.Fits a) ∧
        (encodeAll codec.encode block).size < 2 ^ 16

/-! ## Vartype list elements -/

/-- The byte size of each POffsetInfoType, as s7commplus `parse_offset_info` reads it
    (selector 0 FbArray, 1/8 Std, 2/9 String, 3/10 Array1Dim, 4/11 ArrayMDim, 5/12 Struct,
    6/13 Struct1Dim, 7/14 StructMDim, 15 FbSfb). -/
def offsetInfoSize : Nat → Nat
  | 0 => 104 | 1 => 4 | 2 => 12 | 3 => 20 | 4 => 68 | 5 => 32 | 6 => 48 | 7 => 96
  | 8 => 4 | 9 => 12 | 10 => 20 | 11 => 68 | 12 => 32 | 13 => 48 | 14 => 96 | 15 => 40
  | _ => 0

/-- One vartype entry: a 12-byte header (LID and symbol CRC as little-endian 32-bit
    words, the software datatype, the big-endian attribute flags, the bit-offset flags)
    and the POffsetInfoType the attribute flags select. -/
structure VartypeElement where
  header : ByteArray
  offsetInfo : ByteArray
  deriving BEq

def byteAt (data : ByteArray) (index : Nat) : UInt8 :=
  if h : index < data.size then data[index] else 0

def littleEndian32 (data : ByteArray) (index : Nat) : UInt32 :=
  (byteAt data index).toUInt32 ||| ((byteAt data (index + 1)).toUInt32 <<< 8) |||
    ((byteAt data (index + 2)).toUInt32 <<< 16) ||| ((byteAt data (index + 3)).toUInt32 <<< 24)

/-- The POffsetInfoType selector: bits 12–15 of the attribute flags. -/
def offsetInfoKind (header : ByteArray) : Nat := (byteAt header 9 >>> 4).toNat

def VartypeElement.lid (element : VartypeElement) : UInt32 := littleEndian32 element.header 0
def VartypeElement.symbolCrc (element : VartypeElement) : UInt32 := littleEndian32 element.header 4
def VartypeElement.softdatatype (element : VartypeElement) : UInt8 := byteAt element.header 8
def VartypeElement.attributeFlags (element : VartypeElement) : UInt16 :=
  UInt16.ofNat ((byteAt element.header 9).toNat * 256 + (byteAt element.header 10).toNat)
def VartypeElement.bitOffsetFlags (element : VartypeElement) : UInt8 := byteAt element.header 11
def VartypeElement.kind (element : VartypeElement) : Nat := offsetInfoKind element.header

def VartypeElement.encode (element : VartypeElement) : ByteArray :=
  element.header ++ element.offsetInfo

def VartypeElement.Fits (element : VartypeElement) : Prop :=
  element.header.size = 12 ∧ element.offsetInfo.size = offsetInfoSize (offsetInfoKind element.header)

def decodeVartypeElement (cursor : Cursor) : Except DecodeError (VartypeElement × Cursor) := do
  let (header, cursor) ← cursor.readBytes 12
  let (offsetInfo, cursor) ← cursor.readBytes (offsetInfoSize (offsetInfoKind header))
  pure ({ header, offsetInfo }, cursor)

/-! ## Varname list elements -/

/-- A name: its length byte, its bytes and a zero byte. -/
def encodeVarname (name : ByteArray) : ByteArray :=
  bytes #[UInt8.ofNat name.size] ++ name ++ bytes #[0]

def VarnameFits (name : ByteArray) : Prop := name.size < 256

def decodeVarname (cursor : Cursor) : Except DecodeError (ByteArray × Cursor) := do
  let (length, cursor) ← cursor.readUInt8
  let (name, cursor) ← cursor.readBytes length.toNat
  let (zero, cursor) ← cursor.readUInt8
  if zero != 0 then throw (.invalidField (cursor.offset - 1) "name not followed by a zero byte")
  pure (name, cursor)

/-! ## Element proofs -/

theorem decodeVartypeElement_encode (element : VartypeElement) (hfit : element.Fits)
    (pre suffix : ByteArray) :
    decodeVartypeElement { data := pre ++ (element.encode ++ suffix), offset := pre.size } =
      .ok (element,
        { data := pre ++ (element.encode ++ suffix),
          offset := pre.size + element.encode.size }) := by
  obtain ⟨hheader, hinfo⟩ := hfit
  have hdata : pre ++ (element.encode ++ suffix) =
      pre ++ (element.header ++ (element.offsetInfo ++ suffix)) := by
    simp [VartypeElement.encode, ByteArray.append_assoc]
  have r1 := Cursor.readBytes_append pre element.header (element.offsetInfo ++ suffix)
  have r2 := Cursor.readBytes_append (pre ++ element.header) element.offsetInfo suffix
  simp only [ByteArray.append_assoc, ByteArray.size_append] at r2
  rw [hdata]
  unfold decodeVartypeElement
  rw [← hheader, r1]
  simp only [bind, Except.bind]
  rw [← hinfo, r2]
  simp [pure, Except.pure, VartypeElement.encode, Nat.add_assoc]

theorem decodeVartypeElement_canonical (cursor next : Cursor) (element : VartypeElement)
    (h : decodeVartypeElement cursor = .ok (element, next)) :
    next.data = cursor.data ∧ cursor.offset + element.encode.size = next.offset ∧
      cursor.data.extract cursor.offset next.offset = element.encode ∧ element.Fits := by
  simp only [decodeVartypeElement, bind, Except.bind] at h
  split at h
  · contradiction
  · rename_i _ r1 h1
    split at h
    · contradiction
    · rename_i _ r2 h2
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have s1 := readBytes_size _ _ _ _ h1
      have s2 := readBytes_size _ _ _ _ h2
      obtain ⟨p1, n1⟩ := readBytes_extract _ _ _ _ h1
      obtain ⟨p2, n2⟩ := readBytes_extract _ _ _ _ h2
      rw [n1] at p2 n2
      have hsize : cursor.offset + 12 ≤ cursor.data.size := by
        have := ByteArray.size_extract (a := cursor.data) (b := cursor.offset)
          (e := cursor.offset + 12)
        rw [← p1, s1] at this
        omega
      refine ⟨by rw [n2], by rw [n2]; simp [VartypeElement.encode, s1, s2]; omega, ?_, s1, s2⟩
      rw [n2]
      simp only [VartypeElement.encode]
      rw [p1, p2]
      simp only
      rw [ByteArray.extract_append_extract_of_le _ (by omega) (by omega), ← p1]

theorem decodeVarname_encode (name : ByteArray) (hfit : VarnameFits name) (pre suffix : ByteArray) :
    decodeVarname { data := pre ++ (encodeVarname name ++ suffix), offset := pre.size } =
      .ok (name,
        { data := pre ++ (encodeVarname name ++ suffix),
          offset := pre.size + (encodeVarname name).size }) := by
  have hdata : pre ++ (encodeVarname name ++ suffix) =
      pre ++ (bytes #[UInt8.ofNat name.size] ++ (name ++ (bytes #[0] ++ suffix))) := by
    simp [encodeVarname, ByteArray.append_assoc]
  have hlen : (UInt8.ofNat name.size).toNat = name.size := by
    unfold VarnameFits at hfit
    simp; omega
  have r1 := Cursor.readUInt8_append_byte pre (name ++ (bytes #[0] ++ suffix)) (UInt8.ofNat name.size)
  have r2 := Cursor.readBytes_append (pre ++ bytes #[UInt8.ofNat name.size]) name (bytes #[0] ++ suffix)
  have r3 := Cursor.readUInt8_append_byte (pre ++ bytes #[UInt8.ofNat name.size] ++ name) suffix 0
  simp only [ByteArray.append_assoc, ByteArray.size_append, bytes_size, List.size_toArray,
    List.length_cons, List.length_nil] at r1 r2 r3
  rw [hdata]
  unfold decodeVarname
  rw [r1]
  simp only [bind, Except.bind]
  rw [hlen, show pre.size + 1 = pre.size + (0 + 1) by omega, r2]
  rw [show pre.size + (0 + 1) + name.size = pre.size + (0 + 1 + name.size) by omega]
  simp only
  rw [r3]
  simp [pure, Except.pure, encodeVarname, Nat.add_assoc]

theorem decodeVarname_canonical (cursor next : Cursor) (name : ByteArray)
    (h : decodeVarname cursor = .ok (name, next)) :
    next.data = cursor.data ∧ cursor.offset + (encodeVarname name).size = next.offset ∧
      cursor.data.extract cursor.offset next.offset = encodeVarname name ∧ VarnameFits name := by
  simp only [decodeVarname, bind, Except.bind] at h
  split at h
  · contradiction
  · rename_i _ r1 h1
    split at h
    · contradiction
    · rename_i _ r2 h2
      split at h
      · contradiction
      · rename_i _ r3 h3
        split at h
        · simp [throw, throwThe, MonadExceptOf.throw] at h
        · rename_i hzero
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨l1, x1, n1⟩ := readUInt8_extract _ _ _ h1
          have s2 := readBytes_size _ _ _ _ h2
          obtain ⟨p2, n2⟩ := readBytes_extract _ _ _ _ h2
          rw [n1] at p2 n2
          rw [n2] at h3
          obtain ⟨l3, x3, n3⟩ := readUInt8_extract _ _ _ h3
          simp only at x3 l3 n3 p2
          have hz : r3.fst = 0 := by simpa using hzero
          have hfit : VarnameFits r2.fst := by
            unfold VarnameFits; rw [s2]; exact r1.fst.toNat_lt
          have hsz : (UInt8.ofNat r2.fst.size) = r1.fst := by
            rw [s2]; simp
          refine ⟨by rw [n3], by rw [n3]; simp [encodeVarname, s2]; omega, ?_, hfit⟩
          rw [n3]
          simp only [encodeVarname, hsz]
          rw [x1, p2, ← hz, x3]
          rw [ByteArray.extract_append_extract_of_le _ (by omega) (by omega),
            ByteArray.extract_append_extract_of_le _ (by omega) (by omega)]

/-- The vartype element codec. -/
def vartypeCodec : ElementCodec VartypeElement where
  encode := VartypeElement.encode
  decode := decodeVartypeElement
  Fits := VartypeElement.Fits
  nonempty := fun element hfit => by
    simp [VartypeElement.encode, hfit.1]; omega
  decode_encode := decodeVartypeElement_encode
  canonical := decodeVartypeElement_canonical

/-- The varname element codec. -/
def varnameCodec : ElementCodec ByteArray where
  encode := encodeVarname
  decode := decodeVarname
  Fits := VarnameFits
  nonempty := fun name _ => by simp [encodeVarname]
  decode_encode := decodeVarname_encode
  canonical := decodeVarname_canonical

/-! ## Elements up to the end of a block -/

theorem encodeAll_length_le {α : Type} (codec : ElementCodec α) (elements : List α)
    (hfit : ∀ a ∈ elements, codec.Fits a) :
    elements.length ≤ (encodeAll codec.encode elements).size := by
  induction elements with
  | nil => simp
  | cons a rest ih =>
    have h1 := codec.nonempty a (hfit a (by simp))
    have h2 := ih (fun b hb => hfit b (by simp [hb]))
    simp [encodeAll, ByteArray.size_append]
    omega

theorem decodeUntilEnd_encode {α : Type} (codec : ElementCodec α) (elements : List α)
    (hfit : ∀ a ∈ elements, codec.Fits a) (pre : ByteArray) (fuel : Nat)
    (hfuel : elements.length ≤ fuel) :
    decodeUntilEnd codec fuel { data := pre ++ encodeAll codec.encode elements, offset := pre.size } =
      .ok elements := by
  induction elements generalizing pre fuel with
  | nil =>
    cases fuel <;> simp [decodeUntilEnd, encodeAll]
  | cons a rest ih =>
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hfuel; omega⟩
    have hne := codec.nonempty a (hfit a (by simp))
    have hrest := ih (fun b hb => hfit b (by simp [hb])) (pre ++ codec.encode a) fuel
      (by simp at hfuel; omega)
    have hdec := codec.decode_encode a (hfit a (by simp)) pre (encodeAll codec.encode rest)
    simp only [ByteArray.append_assoc, ByteArray.size_append] at hrest
    simp only [decodeUntilEnd, encodeAll, ByteArray.size_append]
    split
    · rename_i hc
      omega
    · rw [hdec]
      simp only [bind, Except.bind]
      rw [hrest]
      rfl

theorem decodeUntilEnd_canonical {α : Type} (codec : ElementCodec α) (fuel : Nat) (cursor : Cursor)
    (elements : List α) (h : decodeUntilEnd codec fuel cursor = .ok elements) :
    cursor.data.extract cursor.offset cursor.data.size = encodeAll codec.encode elements ∧
      ∀ a ∈ elements, codec.Fits a := by
  induction fuel generalizing cursor elements with
  | zero =>
    simp only [decodeUntilEnd] at h
    split at h
    · rename_i hend
      simp only [Except.ok.injEq] at h
      subst h
      refine ⟨?_, by simp⟩
      simp [encodeAll, ByteArray.extract_eq_empty_iff]
      omega
    · contradiction
  | succ fuel ih =>
    simp only [decodeUntilEnd] at h
    split at h
    · rename_i hend
      simp only [Except.ok.injEq] at h
      subst h
      refine ⟨?_, by simp⟩
      simp [encodeAll, ByteArray.extract_eq_empty_iff]
      omega
    · rename_i hend
      simp only [bind, Except.bind] at h
      split at h
      · contradiction
      · rename_i _ r1 h1
        split at h
        · contradiction
        · rename_i _ r2 h2
          simp only [pure, Except.pure, Except.ok.injEq] at h
          subst h
          obtain ⟨hd1, hoff1, hx1, hf1⟩ := codec.canonical _ _ _ h1
          obtain ⟨hx2, hf2⟩ := ih _ _ h2
          rw [hd1] at hx2
          refine ⟨?_, ?_⟩
          · simp only [encodeAll]
            rw [← hx1, ← hx2]
            have : r1.snd.offset ≤ cursor.data.size := by
              have := ByteArray.size_extract (a := cursor.data) (b := cursor.offset) (e := r1.snd.offset)
              rw [hx1] at this
              have := codec.nonempty _ hf1
              omega
            rw [ByteArray.extract_append_extract_of_le _ (by omega) (by omega)]
          · intro b hb
            simp only [List.mem_cons] at hb
            rcases hb with rfl | hb
            · exact hf1
            · exact hf2 b hb

/-! ## Blocked-list proofs -/

/-- A block's elements, in a block's own bytes, decode back. -/
theorem decodeUntilEnd_block {α : Type} (codec : ElementCodec α) (elements : List α)
    (hfit : ∀ a ∈ elements, codec.Fits a) (fuel : Nat)
    (hfuel : (encodeAll codec.encode elements).size ≤ fuel) :
    decodeUntilEnd codec fuel { data := encodeAll codec.encode elements, offset := 0 } =
      .ok elements := by
  have h := decodeUntilEnd_encode codec elements hfit ByteArray.empty fuel
    (Nat.le_trans (encodeAll_length_le codec elements hfit) hfuel)
  simpa using h

theorem encodeAll_pos {α : Type} (codec : ElementCodec α) (elements : List α)
    (hfit : ∀ a ∈ elements, codec.Fits a) (hne : elements ≠ []) :
    0 < (encodeAll codec.encode elements).size := by
  have := encodeAll_length_le codec elements hfit
  have : 0 < elements.length := List.length_pos_iff.mpr hne
  omega

theorem uint16_ofNat_toNat_of_lt (n : Nat) (h : n < 2 ^ 16) : (UInt16.ofNat n).toNat = n := by
  simp; omega

theorem decodeLaterBlocks_encode {α : Type} (codec : ElementCodec α) (blocks : List (List α))
    (hfit : ∀ block ∈ blocks, block ≠ [] ∧ (∀ a ∈ block, codec.Fits a) ∧
      (encodeAll codec.encode block).size < 2 ^ 16)
    (pre suffix : ByteArray) (fuel : Nat) (hfuel : blocks.length < fuel) :
    decodeLaterBlocks codec fuel
        { data := pre ++ (encodeLaterBlocks codec.encode blocks ++ suffix), offset := pre.size } =
      .ok (blocks,
        { data := pre ++ (encodeLaterBlocks codec.encode blocks ++ suffix),
          offset := pre.size + (encodeLaterBlocks codec.encode blocks).size }) := by
  induction blocks generalizing pre fuel with
  | nil =>
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hfuel; omega⟩
    simp only [decodeLaterBlocks, encodeLaterBlocks]
    rw [Cursor.readUInt16BE_append_uint16BE]
    simp [bind, Except.bind, pure, Except.pure]
  | cons block rest ih =>
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hfuel; omega⟩
    obtain ⟨hne, hfits, hsize⟩ := hfit block (by simp)
    have hpos := encodeAll_pos codec block hfits hne
    let body := encodeAll codec.encode block
    have hlen := uint16_ofNat_toNat_of_lt body.size hsize
    have hdata : pre ++ (encodeLaterBlocks codec.encode (block :: rest) ++ suffix) =
        pre ++ (uint16BE (UInt16.ofNat body.size) ++
          (body ++ (encodeLaterBlocks codec.encode rest ++ suffix))) := by
      simp [encodeLaterBlocks, encodeBlock, body, ByteArray.append_assoc]
    have r1 := Cursor.readUInt16BE_append_uint16BE pre
      (body ++ (encodeLaterBlocks codec.encode rest ++ suffix)) (UInt16.ofNat body.size)
    have r2 := Cursor.readBytes_append (pre ++ uint16BE (UInt16.ofNat body.size)) body
      (encodeLaterBlocks codec.encode rest ++ suffix)
    have r3 := ih (fun b hb => hfit b (by simp [hb])) (pre ++ uint16BE (UInt16.ofNat body.size) ++ body)
      fuel (by simp at hfuel; omega)
    simp only [ByteArray.append_assoc, ByteArray.size_append, uint16BE_size] at r2 r3
    rw [hdata]
    simp only [decodeLaterBlocks]
    rw [r1]
    simp only [bind, Except.bind]
    have hnz : ¬ (UInt16.ofNat body.size = 0) := by
      intro h0
      have h1 := hlen
      rw [h0, show (0 : UInt16).toNat = 0 from rfl] at h1
      change 0 < body.size at hpos
      omega
    simp only [hnz, ite_false]
    rw [hlen, r2]
    simp only
    rw [decodeUntilEnd_block codec block hfits body.size (Nat.le_refl _)]
    simp only
    rw [show pre.size + 2 + body.size = pre.size + (2 + body.size) by omega, r3]
    simp [pure, Except.pure, encodeLaterBlocks, encodeBlock, body, ByteArray.size_append,
      Nat.add_assoc]

theorem decodeLaterBlocks_canonical {α : Type} (codec : ElementCodec α) (fuel : Nat)
    (cursor next : Cursor) (blocks : List (List α))
    (h : decodeLaterBlocks codec fuel cursor = .ok (blocks, next)) :
    next.data = cursor.data ∧ cursor.offset ≤ next.offset ∧
      cursor.data.extract cursor.offset next.offset = encodeLaterBlocks codec.encode blocks ∧
      ∀ block ∈ blocks, block ≠ [] ∧ (∀ a ∈ block, codec.Fits a) ∧
        (encodeAll codec.encode block).size < 2 ^ 16 := by
  induction fuel generalizing cursor next blocks with
  | zero => simp [decodeLaterBlocks] at h
  | succ fuel ih =>
    simp only [decodeLaterBlocks, bind, Except.bind] at h
    split at h
    · contradiction
    · rename_i _ r1 h1
      obtain ⟨l1, x1, n1⟩ := readUInt16BE_extract _ _ _ h1
      split at h
      · rename_i hzero
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨by rw [n1], by rw [n1]; simp, ?_, by simp⟩
        rw [n1]
        simp only [encodeLaterBlocks]
        rw [← x1, hzero]
      · rename_i hnz
        split at h
        · contradiction
        · rename_i _ r2 h2
          split at h
          · contradiction
          · rename_i _ elements h3
            split at h
            · contradiction
            · rename_i _ r4 h4
              simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              have s2 := readBytes_size _ _ _ _ h2
              obtain ⟨p2, n2⟩ := readBytes_extract _ _ _ _ h2
              rw [n1] at p2 n2
              simp only at p2 n2
              obtain ⟨x3, f3⟩ := decodeUntilEnd_canonical codec _ _ _ h3
              simp only [ByteArray.extract_zero_size] at x3
              obtain ⟨d4, le4, x4, f4⟩ := ih _ _ _ h4
              rw [n2] at d4 le4 x4
              simp only at d4 le4 x4
              have hpos : 0 < r1.fst.toNat := by
                have : r1.fst.toNat ≠ 0 := fun h0 => hnz (UInt16.toNat_inj.mp (by simpa using h0))
                omega
              have hlt := r1.fst.toNat_lt
              have hbound : cursor.offset + 2 + r1.fst.toNat ≤ cursor.data.size := by
                have := ByteArray.size_extract (a := cursor.data) (b := cursor.offset + 2)
                  (e := cursor.offset + 2 + r1.fst.toNat)
                rw [← p2, s2] at this
                omega
              have hne : elements ≠ [] := by
                intro he
                rw [he] at x3
                simp [encodeAll] at x3
                rw [x3] at s2
                simp at s2
                omega
              refine ⟨d4, by omega, ?_, ?_⟩
              · simp only [encodeLaterBlocks, encodeBlock]
                rw [← x3, ← x4, s2, UInt16.ofNat_toNat, x1, p2]
                rw [ByteArray.extract_append_extract_of_le _ (by omega) (by omega),
                  ByteArray.extract_append_extract_of_le _ (by omega) (by omega)]
              · intro block hb
                simp only [List.mem_cons] at hb
                rcases hb with rfl | hb
                · exact ⟨hne, f3, by rw [← x3, s2]; exact hlt⟩
                · exact f4 block hb

theorem encodeLaterBlocks_size {α : Type} (encode : α → ByteArray) (blocks : List (List α)) :
    blocks.length + 2 ≤ (encodeLaterBlocks encode blocks).size := by
  induction blocks with
  | nil => simp [encodeLaterBlocks]
  | cons block rest ih =>
    simp [encodeLaterBlocks, encodeBlock, ByteArray.size_append]
    omega

theorem decodeBlocked_encode {α : Type} (codec : ElementCodec α) (prefixSize : Nat)
    (list : Blocked α) (hfit : list.Fits codec prefixSize) (pre suffix : ByteArray) :
    decodeBlocked codec prefixSize
        { data := pre ++ (list.encode codec.encode ++ suffix), offset := pre.size } =
      .ok (list,
        { data := pre ++ (list.encode codec.encode ++ suffix),
          offset := pre.size + (list.encode codec.encode).size }) := by
  obtain ⟨firstPrefix, blocks⟩ := list
  cases blocks with
  | nil =>
    simp only [Blocked.Fits] at hfit
    subst hfit
    simp only [decodeBlocked, Blocked.encode]
    rw [Cursor.readUInt16BE_append_uint16BE]
    simp [bind, Except.bind, pure, Except.pure]
  | cons first rest =>
    simp only [Blocked.Fits] at hfit
    obtain ⟨hprefix, hfits, hpos, hsize, hrest⟩ := hfit
    let body := firstPrefix ++ encodeAll codec.encode first
    have hlen := uint16_ofNat_toNat_of_lt body.size hsize
    have hdata : pre ++ (Blocked.encode codec.encode { firstPrefix, blocks := first :: rest } ++ suffix) =
        pre ++ (uint16BE (UInt16.ofNat body.size) ++
          (body ++ (encodeLaterBlocks codec.encode rest ++ suffix))) := by
      simp [Blocked.encode, encodeBlock, body, ByteArray.append_assoc]
    have r1 := Cursor.readUInt16BE_append_uint16BE pre
      (body ++ (encodeLaterBlocks codec.encode rest ++ suffix)) (UInt16.ofNat body.size)
    have r2 := Cursor.readBytes_append (pre ++ uint16BE (UInt16.ofNat body.size)) body
      (encodeLaterBlocks codec.encode rest ++ suffix)
    have r3 := decodeLaterBlocks_encode codec rest hrest
      (pre ++ uint16BE (UInt16.ofNat body.size) ++ body) suffix
    simp only [ByteArray.append_assoc, ByteArray.size_append, uint16BE_size] at r2 r3
    have hnz : ¬ (UInt16.ofNat body.size = 0) := by
      intro h0
      have h1 := hlen
      rw [h0, show (0 : UInt16).toNat = 0 from rfl] at h1
      change 0 < body.size at hpos
      omega
    have hfirst : decodeUntilEnd codec body.size { data := body, offset := prefixSize } =
        .ok first := by
      have := decodeUntilEnd_encode codec first hfits firstPrefix body.size (by
        have := encodeAll_length_le codec first hfits
        simp [body, ByteArray.size_append]; omega)
      rw [hprefix] at this
      exact this
    have hsplit : body.extract 0 prefixSize = firstPrefix :=
      ByteArray.extract_append_eq_left hprefix.symm
    rw [hdata]
    simp only [decodeBlocked]
    rw [r1]
    simp only [bind, Except.bind]
    simp only [hnz, ite_false]
    rw [hlen, r2]
    simp only
    have hge : ¬ body.size < prefixSize := by simp [body, ByteArray.size_append, hprefix]
    simp only [hge, ite_false, hfirst]
    have hfuel := encodeLaterBlocks_size codec.encode rest
    rw [show pre.size + 2 + body.size = pre.size + (2 + body.size) by omega, r3 _ (by
      simp only [Cursor.remaining, ByteArray.size_append, uint16BE_size]; omega)]
    simp [pure, Except.pure, hsplit, Blocked.encode, encodeBlock, body, ByteArray.size_append,
      Nat.add_assoc]

theorem decodeBlocked_canonical {α : Type} (codec : ElementCodec α) (prefixSize : Nat)
    (cursor next : Cursor) (list : Blocked α)
    (h : decodeBlocked codec prefixSize cursor = .ok (list, next)) :
    next.data = cursor.data ∧ cursor.offset ≤ next.offset ∧
      cursor.data.extract cursor.offset next.offset = list.encode codec.encode ∧
      list.Fits codec prefixSize := by
  simp only [decodeBlocked, bind, Except.bind] at h
  split at h
  · contradiction
  · rename_i _ r1 h1
    obtain ⟨l1, x1, n1⟩ := readUInt16BE_extract _ _ _ h1
    split at h
    · rename_i hzero
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨by rw [n1], by rw [n1]; simp, ?_, by simp [Blocked.Fits]⟩
      rw [n1]
      simp only [Blocked.encode]
      rw [← x1, hzero]
    · rename_i hnz
      split at h
      · contradiction
      · rename_i _ r2 h2
        split at h
        · simp [throw, throwThe, MonadExceptOf.throw] at h
        · rename_i hge
          split at h
          · contradiction
          · rename_i _ first h3
            split at h
            · contradiction
            · rename_i _ r4 h4
              simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              have s2 := readBytes_size _ _ _ _ h2
              obtain ⟨p2, n2⟩ := readBytes_extract _ _ _ _ h2
              rw [n1] at p2 n2
              simp only at p2 n2
              obtain ⟨x3, f3⟩ := decodeUntilEnd_canonical codec _ _ _ h3
              simp only at x3
              obtain ⟨d4, le4, x4, f4⟩ := decodeLaterBlocks_canonical codec _ _ _ _ h4
              rw [n2] at d4 le4 x4
              simp only at d4 le4 x4
              have hpos : 0 < r1.fst.toNat := by
                have : r1.fst.toNat ≠ 0 := fun h0 => hnz (UInt16.toNat_inj.mp (by simpa using h0))
                omega
              have hlt := r1.fst.toNat_lt
              have hbound : cursor.offset + 2 + r1.fst.toNat ≤ cursor.data.size := by
                have := ByteArray.size_extract (a := cursor.data) (b := cursor.offset + 2)
                  (e := cursor.offset + 2 + r1.fst.toNat)
                rw [← p2, s2] at this
                omega
              have hge' : prefixSize ≤ r2.fst.size := by omega
              have hbody : r2.fst.extract 0 prefixSize ++ encodeAll codec.encode first = r2.fst := by
                rw [← x3, ByteArray.extract_append_extract_of_le _ (by omega) (by omega),
                  ByteArray.extract_zero_size]
              have hpsize : (r2.fst.extract 0 prefixSize).size = prefixSize := by
                simp [ByteArray.size_extract]; omega
              refine ⟨d4, by omega, ?_, ?_⟩
              · simp only [Blocked.encode, encodeBlock]
                rw [hbody, ← x4, s2, UInt16.ofNat_toNat, x1, p2]
                rw [ByteArray.extract_append_extract_of_le _ (by omega) (by omega),
                  ByteArray.extract_append_extract_of_le _ (by omega) (by omega)]
              · simp only [Blocked.Fits]
                exact ⟨hpsize, f3, by rw [hbody, s2]; exact hpos, by rw [hbody, s2]; exact hlt, f4⟩

/-! ## The two lists -/

/-- A vartype list (element `0xAB`): blocked, the first block starting with a 4-byte FirstId. -/
abbrev VartypeList := Blocked VartypeElement

def VartypeList.encode (list : VartypeList) : ByteArray := Blocked.encode VartypeElement.encode list
def VartypeList.Fits (list : VartypeList) : Prop := Blocked.Fits vartypeCodec 4 list
def decodeVartypeList (cursor : Cursor) : Except DecodeError (VartypeList × Cursor) :=
  decodeBlocked vartypeCodec 4 cursor

/-- A varname list (element `0xAC`): blocked names, no prefix. -/
abbrev VarnameList := Blocked ByteArray

def VarnameList.encode (list : VarnameList) : ByteArray := Blocked.encode encodeVarname list
def VarnameList.Fits (list : VarnameList) : Prop := Blocked.Fits varnameCodec 0 list
def decodeVarnameList (cursor : Cursor) : Except DecodeError (VarnameList × Cursor) :=
  decodeBlocked varnameCodec 0 cursor

/-- Every element of a vartype list, block after block. -/
def VartypeList.elements (list : VartypeList) : List VartypeElement := list.blocks.flatten

/-- Every name of a varname list, block after block. -/
def VarnameList.names (list : VarnameList) : List ByteArray := list.blocks.flatten

theorem decodeVartypeList_encode (list : VartypeList) (hfit : list.Fits) (pre suffix : ByteArray) :
    decodeVartypeList { data := pre ++ (list.encode ++ suffix), offset := pre.size } =
      .ok (list,
        { data := pre ++ (list.encode ++ suffix), offset := pre.size + list.encode.size }) :=
  decodeBlocked_encode vartypeCodec 4 list hfit pre suffix

theorem decodeVartypeList_canonical (cursor next : Cursor) (list : VartypeList)
    (h : decodeVartypeList cursor = .ok (list, next)) :
    next.data = cursor.data ∧ cursor.offset ≤ next.offset ∧
      cursor.data.extract cursor.offset next.offset = list.encode ∧ list.Fits :=
  decodeBlocked_canonical vartypeCodec 4 cursor next list h

theorem decodeVarnameList_encode (list : VarnameList) (hfit : list.Fits) (pre suffix : ByteArray) :
    decodeVarnameList { data := pre ++ (list.encode ++ suffix), offset := pre.size } =
      .ok (list,
        { data := pre ++ (list.encode ++ suffix), offset := pre.size + list.encode.size }) :=
  decodeBlocked_encode varnameCodec 0 list hfit pre suffix

theorem decodeVarnameList_canonical (cursor next : Cursor) (list : VarnameList)
    (h : decodeVarnameList cursor = .ok (list, next)) :
    next.data = cursor.data ∧ cursor.offset ≤ next.offset ∧
      cursor.data.extract cursor.offset next.offset = list.encode ∧ list.Fits :=
  decodeBlocked_canonical varnameCodec 0 cursor next list h

end LeanS7CommPlus
