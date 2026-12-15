import LeanS7CommPlus.Access
import LeanS7CommPlus.Tree

/-!
# Data subscription requests

A data subscription is a CreateObject of a Subscription object (class 1001) in the
session's subscription container. Its reference list attribute (1048) says which
variables the PLC samples. The layout is s7commplus `build_subscription_request` and
`_reference_list` (s7commplus/subscription.py), which match the C# reference driver's
trace and the TIA Portal capture of 2026-09-15 that s7commplus's emulator cites
(`_parse_subscription_request`, s7commplus/server.py).

The reference list is a UDInt array with flags `0x20` (a VLQ count, then that many VLQ
values) holding:

- `0x80000000 + change counter * 0x10000`, `0`, the item count;
- for each item: `0x80040000 + LID count + 1`, its reference id, `0`, the access area,
  the symbol CRC, the access sub-area and the LIDs.

`decodeReferenceList` is strict: the flags must be `0x20`, the datatype UDInt, the
reserved words 0 and the high halves of the list and item headers exactly `0x8000..`
and `0x8004`, with no value left over. The emulator's parser is lenient about those
(see `integration/fuzz.py`, kind `reflist`). Every VLQ may be in any 32-bit form, as
`Vlq.decodeUInt32` accepts. `decodeReferenceList_encode` and
`decodeReferenceList_canonical` are its round-trip and canonical-form theorems.

`encodeSubscriptionRequest` builds the whole CreateObject payload as
`build_subscription_request` does, and `encodeDeleteSubscription` the DeleteObject
payload of `build_delete_subscription_request`; `Tests.lean` and the fuzzer's `subreq`
kind compare them with s7commplus byte for byte.
-/

namespace LeanS7CommPlus.Subscription

open LeanS7 LeanS7CommPlus

/-! ## The reference list as UDInt values -/

/-- One variable of a subscription: a reference id the notifications carry, and its
    address. -/
structure RefItem where
  referenceId : UInt32
  accessArea : UInt32
  symbolCrc : UInt32
  accessSubArea : UInt32
  lids : List UInt32
  deriving BEq, Repr, DecidableEq

def listHeader (changeCounter : UInt8) : UInt32 :=
  UInt32.ofNat (0x80000000 + changeCounter.toNat * 0x10000)

def itemHeader (ids : Nat) : UInt32 :=
  UInt32.ofNat (0x80040000 + ids)

def RefItem.values (item : RefItem) : List UInt32 :=
  itemHeader (item.lids.length + 1) :: item.referenceId :: 0 :: item.accessArea ::
    item.symbolCrc :: item.accessSubArea :: item.lids

def itemsValues : List RefItem → List UInt32
  | [] => []
  | item :: rest => item.values ++ itemsValues rest

def referenceValues (changeCounter : UInt8) (items : List RefItem) : List UInt32 :=
  listHeader changeCounter :: 0 :: UInt32.ofNat items.length :: itemsValues items

/-- `count` items, using up every value. -/
def parseItems : Nat → List UInt32 → Option (List RefItem)
  | 0, [] => some []
  | 0, _ :: _ => none
  | count + 1, header :: referenceId :: reserved :: accessArea :: symbolCrc :: accessSubArea :: rest =>
    if header.toNat / 0x10000 = 0x8004 ∧ 2 ≤ header.toNat % 0x10000 ∧ reserved = 0 ∧
        header.toNat % 0x10000 - 1 ≤ rest.length then
      (parseItems count (rest.drop (header.toNat % 0x10000 - 1))).map fun items =>
        { referenceId, accessArea, symbolCrc, accessSubArea,
          lids := rest.take (header.toNat % 0x10000 - 1) } :: items
    else none
  | _ + 1, _ => none

/-- The change counter and items of a reference list's values. -/
def parseReferenceValues : List UInt32 → Option (UInt8 × List RefItem)
  | header :: reserved :: count :: rest =>
    if header.toNat % 0x10000 = 0 ∧ header.toNat / 0x1000000 = 0x80 ∧ reserved = 0 then
      (parseItems count.toNat rest).map fun items =>
        (UInt8.ofNat (header.toNat / 0x10000 % 0x100), items)
    else none
  | _ => none

/-- An item the list can carry: at least one LID, and the LID count fits the 16-bit
    half of its header. -/
def RefItem.Fits (item : RefItem) : Prop :=
  1 ≤ item.lids.length ∧ item.lids.length + 1 < 0x10000

theorem itemHeader_toNat (ids : Nat) (h : ids < 0x10000) :
    (itemHeader ids).toNat = 0x80040000 + ids := by
  unfold itemHeader; rw [UInt32.toNat_ofNat']; omega

theorem listHeader_toNat (changeCounter : UInt8) :
    (listHeader changeCounter).toNat = 0x80000000 + changeCounter.toNat * 0x10000 := by
  unfold listHeader; rw [UInt32.toNat_ofNat']; have := changeCounter.toNat_lt; omega

theorem parseItems_itemsValues (items : List RefItem) (hfit : ∀ item ∈ items, item.Fits) :
    parseItems items.length (itemsValues items) = some items := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
    obtain ⟨h1, h2⟩ := hfit item (by simp)
    have hrest := ih (fun i hi => hfit i (by simp [hi]))
    have hh := itemHeader_toNat (item.lids.length + 1) h2
    have hdiv : (itemHeader (item.lids.length + 1)).toNat / 0x10000 = 0x8004 := by omega
    have hmod : (itemHeader (item.lids.length + 1)).toNat % 0x10000 = item.lids.length + 1 := by
      omega
    simp only [itemsValues, RefItem.values, List.length_cons, List.cons_append, parseItems,
      hdiv, hmod, Nat.add_sub_cancel, List.length_append, true_and,
      List.take_left', List.drop_left', hrest, Option.map_some]
    split
    · rfl
    · exfalso; omega

theorem parseReferenceValues_referenceValues (changeCounter : UInt8) (items : List RefItem)
    (hfit : ∀ item ∈ items, item.Fits) (hlen : items.length < 2 ^ 32) :
    parseReferenceValues (referenceValues changeCounter items) = some (changeCounter, items) := by
  have hh := listHeader_toNat changeCounter
  have hc := changeCounter.toNat_lt
  have hcount : (UInt32.ofNat items.length).toNat = items.length := by
    rw [UInt32.toNat_ofNat']; omega
  simp only [referenceValues, parseReferenceValues, hcount, parseItems_itemsValues items hfit,
    Option.map_some]
  split
  · simp only [Option.some.injEq, Prod.mk.injEq, and_true]
    apply UInt8.toNat_inj.mp
    rw [UInt8.toNat_ofNat']
    omega
  · exfalso; simp only [and_true] at *; omega

theorem itemHeader_of (header : UInt32) (h : header.toNat / 0x10000 = 0x8004) :
    itemHeader (header.toNat % 0x10000) = header := by
  apply UInt32.toNat_inj.mp
  rw [itemHeader_toNat _ (Nat.mod_lt _ (by decide))]
  omega

theorem parseItems_canonical (count : Nat) (values : List UInt32) (items : List RefItem)
    (h : parseItems count values = some items) :
    values = itemsValues items ∧ items.length = count ∧ ∀ item ∈ items, item.Fits := by
  induction count generalizing values items with
  | zero =>
    cases values with
    | nil =>
      simp only [parseItems, Option.some.injEq] at h
      subst h; exact ⟨rfl, rfl, by simp⟩
    | cons _ _ => simp [parseItems] at h
  | succ count ih =>
    match values, h with
    | header :: referenceId :: reserved :: accessArea :: symbolCrc :: accessSubArea :: rest, h =>
      simp only [parseItems] at h
      split at h
      · rename_i hc
        obtain ⟨hdiv, hlo, hres, hle⟩ := hc
        cases hp : parseItems count (rest.drop (header.toNat % 0x10000 - 1)) with
        | none => simp [hp] at h
        | some others =>
          simp only [hp, Option.map_some, Option.some.injEq] at h
          subst h
          obtain ⟨hv, hl, hf⟩ := ih _ _ hp
          have hhi := header.toNat_lt
          have hlen : (rest.take (header.toNat % 0x10000 - 1)).length + 1 = header.toNat % 0x10000 := by
            simp only [List.length_take]; omega
          refine ⟨?_, by simp [hl], ?_⟩
          · simp only [itemsValues, RefItem.values, hlen, itemHeader_of header hdiv, hres,
              List.cons_append, ← hv, List.take_append_drop]
          · intro item hitem
            simp only [List.mem_cons] at hitem
            rcases hitem with rfl | hitem
            · simp only [RefItem.Fits, List.length_take]; omega
            · exact hf item hitem
      · contradiction
    | [], h => simp [parseItems] at h
    | [_], h => simp [parseItems] at h
    | [_, _], h => simp [parseItems] at h
    | [_, _, _], h => simp [parseItems] at h
    | [_, _, _, _], h => simp [parseItems] at h
    | [_, _, _, _, _], h => simp [parseItems] at h

theorem parseReferenceValues_canonical (values : List UInt32) (changeCounter : UInt8)
    (items : List RefItem) (h : parseReferenceValues values = some (changeCounter, items)) :
    values = referenceValues changeCounter items ∧ (∀ item ∈ items, item.Fits) ∧
      items.length < 2 ^ 32 := by
  match values, h with
  | header :: reserved :: count :: rest, h =>
    simp only [parseReferenceValues] at h
    split at h
    · rename_i hc
      obtain ⟨hlo, hhi, hres⟩ := hc
      cases hp : parseItems count.toNat rest with
      | none => simp [hp] at h
      | some others =>
        simp only [hp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hv, hl, hf⟩ := parseItems_canonical _ _ _ hp
        have hlt := header.toNat_lt
        have hclt := count.toNat_lt
        refine ⟨?_, hf, by omega⟩
        have hheader : listHeader (UInt8.ofNat (header.toNat / 0x10000 % 0x100)) = header := by
          apply UInt32.toNat_inj.mp
          rw [listHeader_toNat, UInt8.toNat_ofNat']
          omega
        simp only [referenceValues, hheader, hres, hl, UInt32.ofNat_toNat, ← hv]
    · contradiction
  | [], h => simp [parseReferenceValues] at h
  | [_], h => simp [parseReferenceValues] at h
  | [_, _], h => simp [parseReferenceValues] at h

/-! ## The reference list on the wire -/

/-- A UDInt array: flags `0x20`, datatype UDInt, a VLQ count and the VLQ values. -/
def encodeUDIntArray (values : List UInt32) : ByteArray :=
  bytes #[0x20] ++ bytes #[DataType.udint] ++ Vlq.encodeUInt32 (UInt32.ofNat values.length) ++
    encodeVlqList values

def decodeUDIntArray (cursor : Cursor) : Except DecodeError (List UInt32 × Cursor) := do
  let (flags, cursor) ← cursor.readUInt8
  let (datatype, cursor) ← cursor.readUInt8
  if flags ≠ 0x20 ∨ datatype ≠ DataType.udint then
    throw (.invalidField (cursor.offset - 2) "the reference list is not a UDInt array")
  let (count, cursor) ← Vlq.decodeUInt32 cursor
  decodeVlqList count.toNat cursor

def encodeReferenceList (changeCounter : UInt8) (items : List RefItem) : ByteArray :=
  encodeUDIntArray (referenceValues changeCounter items)

/-- The change counter and items of a reference list attribute value. -/
def decodeReferenceList (cursor : Cursor) :
    Except DecodeError ((UInt8 × List RefItem) × Cursor) := do
  let (values, cursor) ← decodeUDIntArray cursor
  match parseReferenceValues values with
  | some result => pure (result, cursor)
  | none => throw (.invalidField cursor.offset "malformed subscription reference list")

theorem decodeUDIntArray_encode (values : List UInt32) (hlen : values.length < 2 ^ 32)
    (pre suffix : ByteArray) :
    decodeUDIntArray { data := pre ++ (encodeUDIntArray values ++ suffix), offset := pre.size } =
      .ok (values,
        { data := pre ++ (encodeUDIntArray values ++ suffix),
          offset := pre.size + (encodeUDIntArray values).size }) := by
  have hcount : (UInt32.ofNat values.length).toNat = values.length := by
    rw [UInt32.toNat_ofNat']; omega
  have r1 := Cursor.readUInt8_append_byte (pre ++ bytes #[0x20])
    (Vlq.encodeUInt32 (UInt32.ofNat values.length) ++ (encodeVlqList values ++ suffix)) DataType.udint
  have r2 := Vlq.decodeUInt32_encodeUInt32 (UInt32.ofNat values.length)
    (pre ++ bytes #[0x20] ++ bytes #[DataType.udint]) (encodeVlqList values ++ suffix)
  have r3 := decodeVlqList_encode values
    (pre ++ bytes #[0x20] ++ bytes #[DataType.udint] ++ Vlq.encodeUInt32 (UInt32.ofNat values.length))
    suffix
  simp only [ByteArray.size_append, bytes_size, List.size_toArray, List.length_cons,
    List.length_nil] at r1 r2 r3
  simp only [ByteArray.append_assoc] at r1 r2 r3
  simp only [encodeUDIntArray, ByteArray.append_assoc]
  unfold decodeUDIntArray
  rw [Cursor.readUInt8_append_byte]
  simp only [bind, Except.bind]
  rw [r1]
  simp only [show ¬ ((0x20 : UInt8) ≠ 0x20 ∨ DataType.udint ≠ DataType.udint) by decide, ite_false]
  rw [r2]
  simp only [hcount]
  rw [r3]
  simp only [ByteArray.size_append, bytes_size, List.size_toArray, List.length_cons,
    List.length_nil, Nat.add_assoc]

theorem decodeReferenceList_encode (changeCounter : UInt8) (items : List RefItem)
    (hfit : ∀ item ∈ items, item.Fits) (hlen : (referenceValues changeCounter items).length < 2 ^ 32)
    (pre suffix : ByteArray) :
    decodeReferenceList
        { data := pre ++ (encodeReferenceList changeCounter items ++ suffix), offset := pre.size } =
      .ok ((changeCounter, items),
        { data := pre ++ (encodeReferenceList changeCounter items ++ suffix),
          offset := pre.size + (encodeReferenceList changeCounter items).size }) := by
  have hitems : items.length < 2 ^ 32 := by
    have : items.length ≤ (itemsValues items).length := by
      clear hfit hlen
      induction items with
      | nil => simp [itemsValues]
      | cons item rest ih => simp [itemsValues, RefItem.values]; omega
    simp [referenceValues] at hlen; omega
  unfold decodeReferenceList encodeReferenceList
  rw [decodeUDIntArray_encode _ hlen]
  simp only [bind, Except.bind, parseReferenceValues_referenceValues changeCounter items hfit hitems]
  rfl

/-- The bytes `decodeUDIntArray` accepts: the flags and datatype exactly, then the count
    and the values as VLQs in any 32-bit form. -/
def UDIntArrayForm (values : List UInt32) (input : ByteArray) : Prop :=
  ∃ countBytes valuesBytes,
    input = bytes #[0x20] ++ bytes #[DataType.udint] ++ countBytes ++ valuesBytes ∧
    Vlq.UInt32Form (UInt32.ofNat values.length) countBytes ∧ values.length < 2 ^ 32 ∧
    VlqListForm values valuesBytes

theorem decodeUDIntArray_canonical (cursor next : Cursor) (values : List UInt32)
    (h : decodeUDIntArray cursor = .ok (values, next)) :
    next.data = cursor.data ∧ cursor.offset ≤ next.offset ∧
      UDIntArrayForm values (cursor.data.extract cursor.offset next.offset) := by
  simp only [decodeUDIntArray, bind, Except.bind] at h
  split at h
  · contradiction
  · rename_i _ r1 h1
    obtain ⟨-, hx1, hn1⟩ := readUInt8_extract _ _ _ h1
    split at h
    · contradiction
    · rename_i _ r2 h2
      rw [hn1] at h2
      obtain ⟨-, hx2, hn2⟩ := readUInt8_extract _ _ _ h2
      rcases ite_eq_cases h with ⟨-, h⟩ | ⟨hok, h⟩
      · simp [throw, throwThe, MonadExceptOf.throw] at h
      · have hflags : r1.fst = 0x20 := Decidable.of_not_not fun hne => hok (Or.inl hne)
        have hdt : r2.fst = DataType.udint := Decidable.of_not_not fun hne => hok (Or.inr hne)
        split at h
        · contradiction
        · rename_i _ r3 h3
          rw [hn2] at h3
          obtain ⟨hd3, hle3, hf3⟩ := Vlq.decodeUInt32_form _ _ _ h3
          obtain ⟨hd4, hle4, hlen4, hf4⟩ := decodeVlqList_canonical _ _ _ _ h
          simp only at hd3 hle3 hf3 hx2
          rw [hd3] at hf4
          have hcount : UInt32.ofNat values.length = r3.fst := by
            rw [hlen4, UInt32.ofNat_toNat]
          refine ⟨by rw [hd4, hd3], by omega, _, _, ?_, by rw [hcount]; exact hf3,
            by rw [hlen4]; exact r3.fst.toNat_lt, hf4⟩
          rw [← hflags, ← hdt, hx1, hx2,
            ByteArray.extract_append_extract_of_le _ (by omega) (by omega),
            ByteArray.extract_append_extract_of_le _ (by omega) hle3,
            ByteArray.extract_append_extract_of_le _ (by omega) hle4]

theorem decodeReferenceList_canonical (cursor next : Cursor) (changeCounter : UInt8)
    (items : List RefItem) (h : decodeReferenceList cursor = .ok ((changeCounter, items), next)) :
    next.data = cursor.data ∧ cursor.offset ≤ next.offset ∧
      UDIntArrayForm (referenceValues changeCounter items)
        (cursor.data.extract cursor.offset next.offset) ∧
      (∀ item ∈ items, item.Fits) := by
  simp only [decodeReferenceList, bind, Except.bind] at h
  split at h
  · contradiction
  · rename_i _ r1 h1
    obtain ⟨hd1, hle1, hf1⟩ := decodeUDIntArray_canonical _ _ _ h1
    split at h
    · rename_i result hp
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hv, hfit, -⟩ := parseReferenceValues_canonical _ _ _ hp
      rw [← hv]
      exact ⟨hd1, hle1, hf1, hfit⟩
    · simp [throw, throwThe, MonadExceptOf.throw] at h

/-! ## The CreateObject and DeleteObject payloads -/

/-- What a data subscription asks for. `creditLimit` is the INT attribute's bits
    (s7commplus takes -1 or 0 to 32767); `items` carry their final reference ids. -/
structure Request where
  containerId : UInt32
  relationId : UInt32
  items : List RefItem
  cycleMs : UInt32
  creditLimit : UInt16
  changeCounter : UInt8
  routeMode : UInt8
  deriving BEq, Repr

def subscriptionClass : UInt32 := 1001
def referenceListAttribute : UInt32 := 1048

/-- The object start and the attributes before the reference list. -/
def Request.headItems (request : Request) : List Item :=
  [.objectStart request.relationId subscriptionClass 0 0 0,
   .attribute 233 (.scalar (.wstring ("Subscription_" ++ toString request.relationId.toNat).toUTF8)),
   .attribute 1082 (.scalar (.usint 0)),
   .attribute 1002 (.scalar (.uint 0)),
   .attribute 1003 (.scalar (.lint 0)),
   .attribute 1040 (.scalar (.usint request.routeMode)),
   .attribute 1041 (.scalar (.bool 1))]

/-- The attributes after the reference list and the object end. -/
def Request.tailItems (request : Request) : List Item :=
  [.attribute 1049 (.scalar (.udint request.cycleMs)),
   .attribute 1051 (.scalar (.usint 0)),
   .attribute 1052 (.scalar (.usint 0)),
   .attribute 1053 (.scalar (.int request.creditLimit)),
   .attribute 1054 (.scalar (.uint 0xFFFF)),
   .attribute 1055 (.scalar (.usint 0)),
   .objectEnd]

/-- The request set before the object: the container id, a UDInt 0 and four zero bytes. -/
def Request.requestSet (request : Request) : ByteArray :=
  uint32BE request.containerId ++ (PValue.udint 0).encode ++ uint32BE 0

/-- The CreateObject payload of `build_subscription_request`. The IntegrityId of a V3
    session goes between the request set and the object. -/
def encodeSubscriptionRequest (request : Request) : ByteArray :=
  request.requestSet ++ encodeItems request.headItems ++
    bytes #[0xa3] ++ Vlq.encodeUInt32 referenceListAttribute ++
    encodeReferenceList request.changeCounter request.items ++
    encodeItems request.tailItems ++ uint32BE 0

/-- The DeleteObject payload of `build_delete_subscription_request`: the object id, a
    zero byte, the object qualifier (KeyQualifier 0, a fixed word on V1 sessions) and
    four zero bytes. -/
def encodeDeleteSubscription (subscriptionId : UInt32) (form : QualifierForm) : ByteArray :=
  uint32BE subscriptionId ++ bytes #[0x00] ++ encodeObjectQualifier form 0 ++ uint32BE 0

/-- The DeleteObject payload is nine bytes around the object qualifier: the object id and
    a zero byte before it, four zero bytes after it. -/
theorem encodeDeleteSubscription_size (subscriptionId : UInt32) (form : QualifierForm) :
    (encodeDeleteSubscription subscriptionId form).size = 9 + (encodeObjectQualifier form 0).size := by
  simp only [encodeDeleteSubscription, ByteArray.size_append, uint32BE_size, bytes_size,
    List.size_toArray, List.length_cons, List.length_nil]
  omega

/-- The object qualifier of a DeleteObject payload starts at byte 5 and reads back as
    KeyQualifier 0, ending four bytes before the end of the payload. -/
theorem decodeObjectQualifier_encodeDeleteSubscription (subscriptionId : UInt32) (form : QualifierForm) :
    decodeObjectQualifier form { data := encodeDeleteSubscription subscriptionId form, offset := 5 } =
      .ok (0, { data := encodeDeleteSubscription subscriptionId form,
                offset := (encodeDeleteSubscription subscriptionId form).size - 4 }) := by
  have hpre : (uint32BE subscriptionId ++ bytes #[0x00]).size = 5 := by
    simp [ByteArray.size_append, uint32BE_size, bytes_size]
  have hdata : encodeDeleteSubscription subscriptionId form =
      (uint32BE subscriptionId ++ bytes #[0x00]) ++ (encodeObjectQualifier form 0 ++ uint32BE 0) := by
    simp only [encodeDeleteSubscription, ByteArray.append_assoc]
  have h := decodeObjectQualifier_encode form 0 (uint32BE subscriptionId ++ bytes #[0x00]) (uint32BE 0)
  rw [hpre] at h
  rw [hdata, h]
  simp only [ByteArray.size_append, uint32BE_size, hpre]
  congr 3

/-- The reference list sits where `decodeReferenceList` reads it back. -/
theorem decodeReferenceList_encodeSubscriptionRequest (request : Request)
    (hfit : ∀ item ∈ request.items, item.Fits)
    (hlen : (referenceValues request.changeCounter request.items).length < 2 ^ 32) :
    let pre := request.requestSet ++ encodeItems request.headItems ++ bytes #[0xa3] ++
      Vlq.encodeUInt32 referenceListAttribute
    decodeReferenceList { data := encodeSubscriptionRequest request, offset := pre.size } =
      .ok ((request.changeCounter, request.items),
        { data := encodeSubscriptionRequest request,
          offset := pre.size + (encodeReferenceList request.changeCounter request.items).size }) := by
  intro pre
  have h := decodeReferenceList_encode request.changeCounter request.items hfit hlen pre
    (encodeItems request.tailItems ++ uint32BE 0)
  have hdata : pre ++ (encodeReferenceList request.changeCounter request.items ++
      (encodeItems request.tailItems ++ uint32BE 0)) = encodeSubscriptionRequest request := by
    simp only [pre, encodeSubscriptionRequest, ByteArray.append_assoc]
  rw [hdata] at h
  exact h

end LeanS7CommPlus.Subscription
