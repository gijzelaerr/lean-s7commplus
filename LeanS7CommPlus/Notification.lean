import LeanS7.Binary
import LeanS7CommPlus.Protocol
import LeanS7CommPlus.Access
import LeanS7CommPlus.Reads

/-!
# Subscription notifications

The unsolicited Notification (opcode `0x33`) a PLC sends for a data subscription,
from the opcode to the end of its item list. Layout from the Python reference
(`subscription.parse_subscription_notification`):

- the opcode `0x33`, the subscription object id (`UInt32`, big-endian), three reserved
  `UInt16` words, the credit tick (one byte) and the sequence number (VLQ);
- either a change counter (one nonzero byte), or an eight-byte big-endian timestamp in
  microseconds whose first byte is 0 followed by the change counter. The reference tells
  the two apart by that first byte, so a timestamp is below 2^56 and a change counter
  without a timestamp is not 0;
- the items, each a status byte and its body, ending with status `0x00`:
  `0x92` an item reference (`UInt32`) and a value, `0x9B` a VLQ item reference and a
  value, and `0x03` or `0x13` an item reference (`UInt32`) whose read failed.

Classification: **strict**. The reserved words are kept, not dropped, so decoding is
injective on the bytes it accepts up to the VLQ forms the shared decoders already accept
(`Notification.Form`). The reference is more lenient: it accepts an item list without its
terminator, keeps only the last of two items with the same reference, and skips the
reserved words. A value is decoded with `decodeValue`, as in a read reply; the
reference's padded BLOB form (`xx 14 00 len bytes`) is a BLOB whose root id is 0.
-/

namespace LeanS7CommPlus

open LeanS7

/-- One item of a notification. -/
inductive NotificationItem where
  /-- Status `0x92`: a value for the item with this reference. -/
  | value (reference : UInt32) (value : Value)
  /-- Status `0x9B`: a value for the item whose reference is a VLQ. -/
  | valueVlq (reference : UInt32) (value : Value)
  /-- Status `0x03` or `0x13`: the item with this reference could not be read. -/
  | error (status : UInt8) (reference : UInt32)
  deriving BEq

structure Notification where
  subscriptionId : UInt32
  reserved : UInt16 × UInt16 × UInt16
  creditTick : UInt8
  sequenceNumber : UInt32
  /-- Microseconds; present when the byte after the sequence number is 0. -/
  timestamp : Option UInt64
  changeCounter : UInt8
  items : List NotificationItem
  deriving BEq

def NotificationItem.encode : NotificationItem → ByteArray
  | .value reference v => bytes #[0x92] ++ uint32BE reference ++ v.encode
  | .valueVlq reference v => bytes #[0x9b] ++ Vlq.encodeUInt32 reference ++ v.encode
  | .error status reference => bytes #[status] ++ uint32BE reference

def encodeNotificationItems : List NotificationItem → ByteArray
  | [] => bytes #[0x00]
  | item :: rest => item.encode ++ encodeNotificationItems rest

def encodeNotificationStamp : Option UInt64 → UInt8 → ByteArray
  | none, changeCounter => bytes #[changeCounter]
  | some timestamp, changeCounter => uint64BE timestamp ++ bytes #[changeCounter]

def Notification.encodeHead (n : Notification) : ByteArray :=
  bytes #[notificationOpcode] ++ uint32BE n.subscriptionId ++ uint16BE n.reserved.1 ++
    uint16BE n.reserved.2.1 ++ uint16BE n.reserved.2.2 ++ bytes #[n.creditTick] ++
    Vlq.encodeUInt32 n.sequenceNumber

def Notification.encode (n : Notification) : ByteArray :=
  n.encodeHead ++ encodeNotificationStamp n.timestamp n.changeCounter ++
    encodeNotificationItems n.items

/-- Decode one item, or `none` at the terminating status `0x00`. -/
def decodeNotificationItem (cursor : Cursor) :
    Except DecodeError (Option NotificationItem × Cursor) := do
  let (status, cursor) ← cursor.readUInt8
  if status = 0x00 then pure (none, cursor)
  else if status = 0x92 then
    let (reference, cursor) ← cursor.readUInt32BE
    let (value, cursor) ← decodeValue cursor
    pure (some (.value reference value), cursor)
  else if status = 0x9b then
    let (reference, cursor) ← Vlq.decodeUInt32 cursor
    let (value, cursor) ← decodeValue cursor
    pure (some (.valueVlq reference value), cursor)
  else if status = 0x03 ∨ status = 0x13 then
    let (reference, cursor) ← cursor.readUInt32BE
    pure (some (.error status reference), cursor)
  else .error (.invalidField (cursor.offset - 1) s!"unsupported notification item status {status}")

def decodeNotificationItems : Nat → Cursor → Except DecodeError (List NotificationItem × Cursor)
  | 0, cursor => .error (.invalidField cursor.offset "notification item list is too long")
  | fuel + 1, cursor => do
    let (item, cursor) ← decodeNotificationItem cursor
    match item with
    | none => pure ([], cursor)
    | some item =>
      let (rest, cursor) ← decodeNotificationItems fuel cursor
      pure (item :: rest, cursor)

/-- The optional timestamp and the change counter. -/
def decodeNotificationStamp (cursor : Cursor) :
    Except DecodeError ((Option UInt64 × UInt8) × Cursor) := do
  let (first, next) ← cursor.readUInt8
  if first = 0x00 then
    let (timestamp, cursor) ← cursor.readUInt64BE
    let (changeCounter, cursor) ← cursor.readUInt8
    pure ((some timestamp, changeCounter), cursor)
  else pure ((none, first), next)

/-- Decode a notification from its opcode to the end of its item list. -/
def decodeNotification (cursor : Cursor) : Except DecodeError (Notification × Cursor) := do
  let (opcode, cursor) ← cursor.readUInt8
  if opcode ≠ notificationOpcode then
    throw (.invalidField (cursor.offset - 1) s!"expected a notification, got opcode {opcode}")
  let (subscriptionId, cursor) ← cursor.readUInt32BE
  let (r1, cursor) ← cursor.readUInt16BE
  let (r2, cursor) ← cursor.readUInt16BE
  let (r3, cursor) ← cursor.readUInt16BE
  let (creditTick, cursor) ← cursor.readUInt8
  let (sequenceNumber, cursor) ← Vlq.decodeUInt32 cursor
  let ((timestamp, changeCounter), cursor) ← decodeNotificationStamp cursor
  let (items, cursor) ← decodeNotificationItems cursor.remaining cursor
  pure ({ subscriptionId, reserved := (r1, r2, r3), creditTick, sequenceNumber, timestamp,
          changeCounter, items }, cursor)

/-! ## Round trip -/

def NotificationItem.Fits : NotificationItem → Prop
  | .value _ v => v.Fits
  | .valueVlq _ v => v.Fits
  | .error status _ => status = 0x03 ∨ status = 0x13

/-- What `Notification.encode` needs to be decoded back: the timestamp's first byte is 0,
    a change counter without a timestamp is not 0, and every item fits. -/
def Notification.Fits (n : Notification) : Prop :=
  (match n.timestamp with
    | none => n.changeCounter ≠ 0
    | some timestamp => timestamp.toNat < 2 ^ 56) ∧
  ∀ item ∈ n.items, item.Fits

theorem NotificationItem.encode_size (item : NotificationItem) : 1 ≤ item.encode.size := by
  cases item <;> simp [NotificationItem.encode] <;> omega

theorem encodeNotificationItems_size (items : List NotificationItem) :
    items.length + 1 ≤ (encodeNotificationItems items).size := by
  induction items with
  | nil => simp [encodeNotificationItems]
  | cons item rest ih =>
    have := item.encode_size
    simp only [encodeNotificationItems, ByteArray.size_append, List.length_cons]
    omega

theorem decodeNotificationItem_encode (item : NotificationItem) (hfit : item.Fits)
    (pre suffix : ByteArray) :
    decodeNotificationItem { data := pre ++ (item.encode ++ suffix), offset := pre.size } =
      .ok (some item,
        { data := pre ++ (item.encode ++ suffix), offset := pre.size + item.encode.size }) := by
  cases item with
  | value reference v =>
    have hv : v.Fits := hfit
    have r1 := Cursor.readUInt32BE_append_uint32BE (pre ++ bytes #[0x92])
      (v.encode ++ suffix) reference
    have r2 := decodeValue_encode v hv (pre ++ bytes #[0x92] ++ uint32BE reference) suffix
    simp only [ByteArray.size_append, ByteArray.append_assoc, bytes_size, List.size_toArray,
      List.length_cons, List.length_nil, uint32BE_size] at r1 r2
    simp only [NotificationItem.encode, ByteArray.append_assoc]
    unfold decodeNotificationItem
    rw [Cursor.readUInt8_append_byte]
    simp only [bind, Except.bind, show ¬ ((0x92 : UInt8) = 0x00) by decide, ite_false, ite_true]
    rw [r1]
    simp only
    rw [r2]
    simp only [pure, Except.pure, ByteArray.size_append, bytes_size, List.size_toArray,
      List.length_cons, List.length_nil, uint32BE_size, Nat.add_assoc]
  | valueVlq reference v =>
    have hv : v.Fits := hfit
    have r1 := Vlq.decodeUInt32_encodeUInt32 reference (pre ++ bytes #[0x9b])
      (v.encode ++ suffix)
    have r2 := decodeValue_encode v hv
      (pre ++ bytes #[0x9b] ++ Vlq.encodeUInt32 reference) suffix
    simp only [ByteArray.size_append, ByteArray.append_assoc, bytes_size, List.size_toArray,
      List.length_cons, List.length_nil, Nat.add_assoc, Nat.zero_add] at r1 r2
    simp only [NotificationItem.encode, ByteArray.append_assoc]
    unfold decodeNotificationItem
    rw [Cursor.readUInt8_append_byte]
    simp only [bind, Except.bind, show ¬ ((0x9b : UInt8) = 0x00) by decide,
      show ¬ ((0x9b : UInt8) = 0x92) by decide, ite_false, ite_true]
    rw [r1]
    simp only
    rw [r2]
    simp only [pure, Except.pure, ByteArray.size_append, bytes_size, List.size_toArray,
      List.length_cons, List.length_nil, Nat.add_assoc, Nat.zero_add]
  | error status reference =>
    have r1 := Cursor.readUInt32BE_append_uint32BE (pre ++ bytes #[status]) suffix reference
    simp only [ByteArray.size_append, ByteArray.append_assoc, bytes_size, List.size_toArray,
      List.length_cons, List.length_nil] at r1
    simp only [NotificationItem.encode, ByteArray.append_assoc]
    unfold decodeNotificationItem
    rw [Cursor.readUInt8_append_byte]
    have hfit' : status = 0x03 ∨ status = 0x13 := hfit
    have h0 : ¬ status = 0x00 := by rcases hfit' with rfl | rfl <;> decide
    have h92 : ¬ status = 0x92 := by rcases hfit' with rfl | rfl <;> decide
    have h9b : ¬ status = 0x9b := by rcases hfit' with rfl | rfl <;> decide
    simp only [bind, Except.bind, h0, h92, h9b, hfit', ite_false, ite_true]
    rw [r1]
    simp only [pure, Except.pure, ByteArray.size_append, bytes_size, List.size_toArray,
      List.length_cons, List.length_nil, uint32BE_size, Nat.add_assoc]

theorem decodeNotificationItems_encode (items : List NotificationItem)
    (hfit : ∀ item ∈ items, item.Fits) (fuel : Nat) (hfuel : items.length + 1 ≤ fuel)
    (pre suffix : ByteArray) :
    decodeNotificationItems fuel
        { data := pre ++ (encodeNotificationItems items ++ suffix), offset := pre.size } =
      .ok (items,
        { data := pre ++ (encodeNotificationItems items ++ suffix),
          offset := pre.size + (encodeNotificationItems items).size }) := by
  induction items generalizing fuel pre with
  | nil =>
    obtain ⟨fuel, rfl⟩ : ∃ smaller, fuel = smaller + 1 := ⟨fuel - 1, by simp at hfuel; omega⟩
    simp only [encodeNotificationItems]
    rw [decodeNotificationItems]
    unfold decodeNotificationItem
    rw [Cursor.readUInt8_append_byte]
    simp [bind, Except.bind, pure, Except.pure]
  | cons item rest ih =>
    obtain ⟨fuel, rfl⟩ : ∃ smaller, fuel = smaller + 1 := ⟨fuel - 1, by simp at hfuel; omega⟩
    have r1 := decodeNotificationItem_encode item (hfit item (by simp)) pre
      (encodeNotificationItems rest ++ suffix)
    have r2 := ih (fun i hi => hfit i (by simp [hi])) fuel (by simp at hfuel; omega)
      (pre ++ item.encode)
    simp only [ByteArray.size_append, ByteArray.append_assoc] at r2
    simp only [encodeNotificationItems, ByteArray.append_assoc]
    rw [decodeNotificationItems, r1]
    simp only [bind, Except.bind]
    rw [r2]
    simp only [pure, Except.pure, ByteArray.size_append, Nat.add_assoc]

/-- The first byte of the big-endian encoding of a value below 2^56 is 0. -/
theorem uint64BE_eq_zero_append (value : UInt64) (h : value.toNat < 2 ^ 56) :
    ∃ rest, uint64BE value = bytes #[0x00] ++ rest := by
  let n := value.toNat
  refine ⟨ByteArray.mk #[UInt8.ofNat (n / 281474976710656), UInt8.ofNat (n / 1099511627776),
    UInt8.ofNat (n / 4294967296), UInt8.ofNat (n / 16777216), UInt8.ofNat (n / 65536),
    UInt8.ofNat (n / 256), UInt8.ofNat n], ?_⟩
  have hz : value.toNat / 72057594037927936 = 0 := Nat.div_eq_of_lt (by omega)
  unfold uint64BE
  simp only [hz]
  rfl

theorem decodeNotificationStamp_encode (timestamp : Option UInt64) (changeCounter : UInt8)
    (hfit : match timestamp with
      | none => changeCounter ≠ 0
      | some timestamp => timestamp.toNat < 2 ^ 56)
    (pre suffix : ByteArray) :
    decodeNotificationStamp
        { data := pre ++ (encodeNotificationStamp timestamp changeCounter ++ suffix),
          offset := pre.size } =
      .ok ((timestamp, changeCounter),
        { data := pre ++ (encodeNotificationStamp timestamp changeCounter ++ suffix),
          offset := pre.size + (encodeNotificationStamp timestamp changeCounter).size }) := by
  cases timestamp with
  | none =>
    have hfit' : changeCounter ≠ 0 := hfit
    simp only [encodeNotificationStamp]
    unfold decodeNotificationStamp
    rw [Cursor.readUInt8_append_byte]
    simp [bind, Except.bind, hfit', pure, Except.pure]
  | some timestamp =>
    have hfit' : timestamp.toNat < 2 ^ 56 := hfit
    obtain ⟨rest, hsplit⟩ := uint64BE_eq_zero_append timestamp hfit'
    have hpeek := Cursor.readUInt8_append_byte pre (rest ++ (bytes #[changeCounter] ++ suffix)) 0x00
    have r1 := Cursor.readUInt64BE_append_uint64BE pre (bytes #[changeCounter] ++ suffix) timestamp
    have r2 := Cursor.readUInt8_append_byte (pre ++ uint64BE timestamp) suffix changeCounter
    simp only [ByteArray.size_append, ByteArray.append_assoc] at r2
    simp only [encodeNotificationStamp, ByteArray.append_assoc]
    unfold decodeNotificationStamp
    have hdata : pre ++ (uint64BE timestamp ++ (bytes #[changeCounter] ++ suffix)) =
        pre ++ (bytes #[0x00] ++ (rest ++ (bytes #[changeCounter] ++ suffix))) := by
      conv => lhs; rw [hsplit]
      simp only [ByteArray.append_assoc]
    rw [hdata, hpeek, ← hdata]
    simp only [bind, Except.bind, ite_true]
    rw [r1]
    simp only [uint64BE_size] at r2
    simp only
    rw [r2]
    simp only [pure, Except.pure, ByteArray.size_append, uint64BE_size, bytes_size,
      List.size_toArray, List.length_cons, List.length_nil, Nat.add_assoc]

/-- Decoding a notification built by `Notification.encode` returns it and stops right
    after its item list. -/
theorem decodeNotification_encode (n : Notification) (hfit : n.Fits) (pre suffix : ByteArray) :
    decodeNotification { data := pre ++ (n.encode ++ suffix), offset := pre.size } =
      .ok (n, { data := pre ++ (n.encode ++ suffix), offset := pre.size + n.encode.size }) := by
  obtain ⟨id, ⟨r1, r2, r3⟩, tick, seq, stamp, cc, items⟩ := n
  obtain ⟨hstamp, hitems⟩ := hfit
  simp only at hstamp hitems
  have hsize := encodeNotificationItems_size items
  have e1 := Cursor.readUInt8_append_byte pre
    (uint32BE id ++ (uint16BE r1 ++ (uint16BE r2 ++ (uint16BE r3 ++ (bytes #[tick] ++
      (Vlq.encodeUInt32 seq ++ (encodeNotificationStamp stamp cc ++
        (encodeNotificationItems items ++ suffix)))))))) notificationOpcode
  have e2 := Cursor.readUInt32BE_append_uint32BE (pre ++ bytes #[notificationOpcode])
    (uint16BE r1 ++ (uint16BE r2 ++ (uint16BE r3 ++ (bytes #[tick] ++
      (Vlq.encodeUInt32 seq ++ (encodeNotificationStamp stamp cc ++
        (encodeNotificationItems items ++ suffix))))))) id
  have e3 := Cursor.readUInt16BE_append_uint16BE
    (pre ++ bytes #[notificationOpcode] ++ uint32BE id)
    (uint16BE r2 ++ (uint16BE r3 ++ (bytes #[tick] ++
      (Vlq.encodeUInt32 seq ++ (encodeNotificationStamp stamp cc ++
        (encodeNotificationItems items ++ suffix)))))) r1
  have e4 := Cursor.readUInt16BE_append_uint16BE
    (pre ++ bytes #[notificationOpcode] ++ uint32BE id ++ uint16BE r1)
    (uint16BE r3 ++ (bytes #[tick] ++
      (Vlq.encodeUInt32 seq ++ (encodeNotificationStamp stamp cc ++
        (encodeNotificationItems items ++ suffix))))) r2
  have e5 := Cursor.readUInt16BE_append_uint16BE
    (pre ++ bytes #[notificationOpcode] ++ uint32BE id ++ uint16BE r1 ++ uint16BE r2)
    (bytes #[tick] ++ (Vlq.encodeUInt32 seq ++ (encodeNotificationStamp stamp cc ++
        (encodeNotificationItems items ++ suffix)))) r3
  have e6 := Cursor.readUInt8_append_byte
    (pre ++ bytes #[notificationOpcode] ++ uint32BE id ++ uint16BE r1 ++ uint16BE r2 ++
      uint16BE r3)
    (Vlq.encodeUInt32 seq ++ (encodeNotificationStamp stamp cc ++
        (encodeNotificationItems items ++ suffix))) tick
  have e7 := Vlq.decodeUInt32_encodeUInt32 seq
    (pre ++ bytes #[notificationOpcode] ++ uint32BE id ++ uint16BE r1 ++ uint16BE r2 ++
      uint16BE r3 ++ bytes #[tick])
    (encodeNotificationStamp stamp cc ++ (encodeNotificationItems items ++ suffix))
  have e8 := decodeNotificationStamp_encode stamp cc hstamp
    (pre ++ bytes #[notificationOpcode] ++ uint32BE id ++ uint16BE r1 ++ uint16BE r2 ++
      uint16BE r3 ++ bytes #[tick] ++ Vlq.encodeUInt32 seq)
    (encodeNotificationItems items ++ suffix)
  have e9 := decodeNotificationItems_encode items hitems
    ((pre ++ bytes #[notificationOpcode] ++ uint32BE id ++ uint16BE r1 ++ uint16BE r2 ++
      uint16BE r3 ++ bytes #[tick] ++ Vlq.encodeUInt32 seq ++
      encodeNotificationStamp stamp cc ++ (encodeNotificationItems items ++ suffix)).size -
      (pre ++ bytes #[notificationOpcode] ++ uint32BE id ++ uint16BE r1 ++ uint16BE r2 ++
      uint16BE r3 ++ bytes #[tick] ++ Vlq.encodeUInt32 seq ++
      encodeNotificationStamp stamp cc).size)
    (by simp only [ByteArray.size_append]; omega)
    (pre ++ bytes #[notificationOpcode] ++ uint32BE id ++ uint16BE r1 ++ uint16BE r2 ++
      uint16BE r3 ++ bytes #[tick] ++ Vlq.encodeUInt32 seq ++ encodeNotificationStamp stamp cc)
    suffix
  simp only [ByteArray.size_append, ByteArray.append_assoc, bytes_size, List.size_toArray,
    List.length_cons, List.length_nil, uint32BE_size, uint16BE_size, Nat.add_assoc,
    Nat.zero_add] at e2 e3 e4 e5 e6 e7 e8 e9
  simp only [Notification.encode, Notification.encodeHead, ByteArray.append_assoc]
  unfold decodeNotification
  rw [e1]
  simp only [bind, Except.bind, ne_eq, not_true_eq_false, ite_false]
  try simp only [Nat.add_assoc, Nat.zero_add]
  rw [e2]
  try simp only [Nat.add_assoc, Nat.zero_add]
  rw [e3]
  try simp only [Nat.add_assoc, Nat.zero_add]
  rw [e4]
  try simp only [Nat.add_assoc, Nat.zero_add]
  rw [e5]
  try simp only [Nat.add_assoc, Nat.zero_add]
  rw [e6]
  try simp only [Nat.add_assoc, Nat.zero_add]
  rw [e7]
  try simp only [Nat.add_assoc, Nat.zero_add]
  rw [e8]
  simp only [Cursor.remaining, ByteArray.size_append, bytes_size, List.size_toArray,
    List.length_cons, List.length_nil, uint32BE_size, uint16BE_size, Nat.add_assoc, Nat.zero_add]
  rw [e9]
  simp only [pure, Except.pure, Nat.add_assoc]

/-! ## Canonical form -/

/-- The bytes `decodeNotificationItem` accepts for an item. -/
def NotificationItem.Form : NotificationItem → ByteArray → Prop
  | .value reference v, input =>
    ∃ valueBytes, input = bytes #[0x92] ++ uint32BE reference ++ valueBytes ∧ v.Form valueBytes
  | .valueVlq reference v, input =>
    ∃ referenceBytes valueBytes, input = bytes #[0x9b] ++ referenceBytes ++ valueBytes ∧
      Vlq.UInt32Form reference referenceBytes ∧ v.Form valueBytes
  | .error status reference, input =>
    input = bytes #[status] ++ uint32BE reference ∧ (status = 0x03 ∨ status = 0x13)

/-- The bytes `decodeNotificationStamp` accepts. -/
def NotificationStampForm : Option UInt64 → UInt8 → ByteArray → Prop
  | none, changeCounter, input => input = bytes #[changeCounter] ∧ changeCounter ≠ 0
  | some timestamp, changeCounter, input =>
    input = uint64BE timestamp ++ bytes #[changeCounter] ∧ timestamp.toNat < 2 ^ 56

/-- The bytes `decodeNotification` accepts: the fixed header, the sequence number in any
    32-bit VLQ form, the stamp and the items followed by status `0x00`. -/
def Notification.Form (n : Notification) (input : ByteArray) : Prop :=
  ∃ sequenceBytes stampBytes itemBytes,
    input = bytes #[notificationOpcode] ++ uint32BE n.subscriptionId ++ uint16BE n.reserved.1 ++
      uint16BE n.reserved.2.1 ++ uint16BE n.reserved.2.2 ++ bytes #[n.creditTick] ++
      sequenceBytes ++ stampBytes ++ itemBytes ∧
    Vlq.UInt32Form n.sequenceNumber sequenceBytes ∧
    NotificationStampForm n.timestamp n.changeCounter stampBytes ∧
    ∃ body, itemBytes = body ++ bytes #[0x00] ∧ JoinForm NotificationItem.Form n.items body

theorem decodeNotificationItem_canonical (cursor next : Cursor) (item : Option NotificationItem)
    (h : decodeNotificationItem cursor = .ok (item, next)) :
    next.data = cursor.data ∧ cursor.offset ≤ next.offset ∧
      match item with
      | none => cursor.data.extract cursor.offset next.offset = bytes #[0x00]
      | some item => item.Form (cursor.data.extract cursor.offset next.offset) := by
  simp only [decodeNotificationItem, bind, Except.bind] at h
  split at h
  · contradiction
  · rename_i _ r1 h1
    obtain ⟨-, hx1, hn1⟩ := readUInt8_extract _ _ _ h1
    rw [hn1] at h
    by_cases h0 : r1.fst = 0x00
    · simp only [h0, ite_true, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, by simp, by rw [← hx1, h0]⟩
    · simp only [h0, ite_false] at h
      by_cases h92 : r1.fst = 0x92
      · simp only [h92, ite_true] at h
        split at h
        · contradiction
        · rename_i _ r2 h2
          obtain ⟨-, hx2, hn2⟩ := readUInt32BE_value _ _ _ h2
          rw [hn2] at h
          split at h
          · contradiction
          · rename_i _ r3 h3
            obtain ⟨hd3, hle3, hf3⟩ := decodeValue_canonical _ _ _ h3
            simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            simp only at hd3 hle3 hf3 ⊢
            refine ⟨hd3, by (try dsimp only at *); omega, _, ?_, hf3⟩
            rw [← h92, hx1, hx2, ByteArray.extract_append_extract_of_le _ (by (try dsimp only at *); omega) (by (try dsimp only at *); omega),
              ByteArray.extract_append_extract_of_le _ (by (try dsimp only at *); omega) hle3]
      · simp only [h92, ite_false] at h
        by_cases h9b : r1.fst = 0x9b
        · simp only [h9b, ite_true] at h
          split at h
          · contradiction
          · rename_i _ r2 h2
            obtain ⟨hd2, hle2, hf2⟩ := Vlq.decodeUInt32_form _ _ _ h2
            split at h
            · contradiction
            · rename_i _ r3 h3
              obtain ⟨hd3, hle3, hf3⟩ := decodeValue_canonical _ _ _ h3
              simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              simp only at hd2 hle2 hf2 hd3 hle3 hf3 ⊢
              rw [hd2] at hf3
              refine ⟨by rw [hd3, hd2], by (try dsimp only at *); omega, _, _, ?_, hf2, hf3⟩
              rw [← h9b, hx1, ByteArray.extract_append_extract_of_le _ (by (try dsimp only at *); omega) hle2,
                ByteArray.extract_append_extract_of_le _ (by (try dsimp only at *); omega) hle3]
        · simp only [h9b, ite_false] at h
          split at h
          · rename_i hst
            split at h
            · contradiction
            · rename_i _ r2 h2
              obtain ⟨-, hx2, hn2⟩ := readUInt32BE_value _ _ _ h2
              rw [hn2] at h
              simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              refine ⟨rfl, by (try dsimp only at *); omega, ?_, hst⟩
              rw [hx1, hx2, ByteArray.extract_append_extract_of_le _ (by (try dsimp only at *); omega) (by (try dsimp only at *); omega)]
          · contradiction

theorem decodeNotificationItems_canonical (fuel : Nat) (cursor next : Cursor)
    (items : List NotificationItem) (h : decodeNotificationItems fuel cursor = .ok (items, next)) :
    next.data = cursor.data ∧ cursor.offset ≤ next.offset ∧
      ∃ body, cursor.data.extract cursor.offset next.offset = body ++ bytes #[0x00] ∧
        JoinForm NotificationItem.Form items body := by
  induction fuel generalizing cursor next items with
  | zero => simp [decodeNotificationItems] at h
  | succ fuel ih =>
    simp only [decodeNotificationItems, bind, Except.bind] at h
    split at h
    · contradiction
    · rename_i _ r1 h1
      obtain ⟨oi, c⟩ := r1
      obtain ⟨hd1, hle1, hf1⟩ := decodeNotificationItem_canonical _ _ _ h1
      cases oi with
      | none =>
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hd1, hle1, ByteArray.empty, by simpa using hf1, rfl⟩
      | some item =>
        simp only at h hf1
        split at h
        · contradiction
        · rename_i _ r2 h2
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hd2, hle2, body, hsplit, hbody⟩ := ih _ _ _ h2
          try simp only at hd1 hle1 hf1
          rw [hd1] at hsplit
          refine ⟨by rw [hd2, hd1], by omega,
            cursor.data.extract cursor.offset c.offset ++ body, ?_, _, body, rfl, hf1, hbody⟩
          rw [ByteArray.append_assoc, ← hsplit,
            ByteArray.extract_append_extract_of_le _ hle1 hle2]

/-- A big-endian quad word whose first byte is 0 is below 2^56. -/
theorem lt_of_uint64BE_head (value : UInt64)
    (h : bytes #[0x00] = (uint64BE value).extract 0 1) : value.toNat < 2 ^ 56 := by
  have hbyte : UInt8.ofNat (value.toNat / 72057594037927936) = 0 := by
    have := congrArg (fun b : ByteArray => b.data[0]!) h
    simpa [uint64BE, bytes, ByteArray.extract, ByteArray.copySlice] using this.symm
  have hlt : value.toNat / 72057594037927936 < 256 := by
    have := value.toNat_lt
    omega
  have : value.toNat / 72057594037927936 = 0 := by
    have h2 := congrArg UInt8.toNat hbyte
    simp only [UInt8.toNat_ofNat', UInt8.toNat_zero] at h2
    omega
  omega

theorem decodeNotificationStamp_canonical (cursor next : Cursor)
    (timestamp : Option UInt64) (changeCounter : UInt8)
    (h : decodeNotificationStamp cursor = .ok ((timestamp, changeCounter), next)) :
    next.data = cursor.data ∧ cursor.offset ≤ next.offset ∧
      NotificationStampForm timestamp changeCounter
        (cursor.data.extract cursor.offset next.offset) := by
  simp only [decodeNotificationStamp, bind, Except.bind] at h
  split at h
  · contradiction
  · rename_i _ r1 h1
    obtain ⟨-, hx1, hn1⟩ := readUInt8_extract _ _ _ h1
    by_cases h0 : r1.fst = 0x00
    · simp only [h0, ite_true] at h
      split at h
      · contradiction
      · rename_i _ r2 h2
        obtain ⟨-, hx2, hn2⟩ := readUInt64BE_value _ _ _ h2
        rw [hn2] at h
        split at h
        · contradiction
        · rename_i _ r3 h3
          obtain ⟨-, hx3, hn3⟩ := readUInt8_extract _ _ _ h3
          rw [hn3] at h
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
          refine ⟨rfl, by (try dsimp only at *); omega, ?_, ?_⟩
          · rw [hx2, hx3, ByteArray.extract_append_extract_of_le _ (by (try dsimp only at *); omega) (by (try dsimp only at *); omega)]
          · apply lt_of_uint64BE_head
            rw [hx2, ByteArray.extract_extract, ← h0, hx1]
            congr 1 <;> omega
    · simp only [h0, ite_false, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      rw [hn1]
      exact ⟨rfl, by simp, ⟨hx1.symm, h0⟩⟩

/-- Every notification `decodeNotification` accepts is in `Notification.Form`, and the
    form determines the notification: the decoder drops nothing it reads. -/
theorem decodeNotification_canonical (cursor next : Cursor) (n : Notification)
    (h : decodeNotification cursor = .ok (n, next)) :
    next.data = cursor.data ∧ cursor.offset ≤ next.offset ∧
      n.Form (cursor.data.extract cursor.offset next.offset) := by
  simp only [decodeNotification, bind, Except.bind] at h
  split at h
  · contradiction
  · rename_i _ c1 h1
    obtain ⟨-, x1, n1⟩ := readUInt8_extract _ _ _ h1
    rw [n1] at h
    split at h
    · simp [throw, throwThe, MonadExceptOf.throw] at h
    · rename_i hop
      simp only [ne_eq, Decidable.not_not] at hop
      split at h
      · contradiction
      · rename_i _ c2 h2
        obtain ⟨-, x2, n2⟩ := readUInt32BE_value _ _ _ h2
        rw [n2] at h
        split at h
        · contradiction
        · rename_i _ c3 h3
          obtain ⟨-, x3, n3⟩ := readUInt16BE_extract _ _ _ h3
          rw [n3] at h
          split at h
          · contradiction
          · rename_i _ c4 h4
            obtain ⟨-, x4, n4⟩ := readUInt16BE_extract _ _ _ h4
            rw [n4] at h
            split at h
            · contradiction
            · rename_i _ c5 h5
              obtain ⟨-, x5, n5⟩ := readUInt16BE_extract _ _ _ h5
              rw [n5] at h
              split at h
              · contradiction
              · rename_i _ c6 h6
                obtain ⟨-, x6, n6⟩ := readUInt8_extract _ _ _ h6
                rw [n6] at h
                split at h
                · contradiction
                · rename_i _ c7 h7
                  obtain ⟨d7, l7, f7⟩ := Vlq.decodeUInt32_form _ _ _ h7
                  split at h
                  · contradiction
                  · rename_i _ c8 h8
                    obtain ⟨d8, l8, f8⟩ := decodeNotificationStamp_canonical _ _ _ _ h8
                    split at h
                    · contradiction
                    · rename_i _ c9 h9
                      obtain ⟨d9, l9, body, f9, j9⟩ := decodeNotificationItems_canonical _ _ _ _ h9
                      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                      obtain ⟨rfl, rfl⟩ := h
                      simp only at d7 l7 f7 d8 l8 f8 d9 l9 f9 x2 x3 x4 x5 x6 ⊢
                      rw [d7] at f8
                      rw [d8, d7] at f9
                      refine ⟨by rw [d9, d8, d7], by (try dsimp only at *); omega, _, _, _, ?_, f7, f8, body, f9, j9⟩
                      rw [← hop, x1, x2, x3, x4, x5, x6]
                      repeat rw [ByteArray.extract_append_extract_of_le]
                      all_goals ((try dsimp only at *); omega)

end LeanS7CommPlus
