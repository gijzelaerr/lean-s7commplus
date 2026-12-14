import LeanS7.Binary
import LeanS7CommPlus.Protocol
import LeanS7CommPlus.Tree
import LeanS7CommPlus.Reads
import LeanS7CommPlus.Notification

/-!
# Alarm notifications

The Notification (opcode `0x33`) a PLC sends for an alarm subscription. Layout from the
Python reference (`alarm.parse_alarm_notification`):

- the notification head of `LeanS7CommPlus.Notification` with an empty item list (the
  status `0x00` that ends the data-change values);
- when the next byte is present and not 0, the alarm part: the alarm subscription id
  (`UInt32`, big-endian), a reserved word, the return value `0x81`, then the alarm
  objects, each an object tree (`decodeTree`), as long as the next byte is `0xA1`.

The alarm objects' attributes hold values that read replies rarely carry: arrays of BLOBs
(an alarm's associated values) and sparse BLOB arrays (its texts, keyed by language and
text id). `LeanS7CommPlus.Tree` decodes both.

Classification: **strict**. `decodeAlarmNotification_encode` is the round trip and
`decodeAlarmNotification_canonical` says an accepted notification is exactly its parts in
`AlarmNotification.Form`. The reference is more lenient and lossy:

- it accepts a head whose value list is cut off at the end of the frame;
- it reads scalars with any flags byte, arrays with flags `0x20` and sparse arrays of any
  datatype, and it does not read an object's attribute flags;
- it keeps only the objects whose class is the alarm class (2681), and of those only
  named attributes;
- with a timestamp it reports a change counter of 0 and drops the counter byte after the
  timestamp, which the data-notification parser reports;
- a subscription id of 0 is replaced by the alarm subscription id.

The decoder keeps all of these, so the alarm view of the differential fuzzer
(`integration/fuzz.py`) is computed from the decoded objects.
-/

namespace LeanS7CommPlus

open LeanS7

/-- The return value before the alarm objects. -/
def alarmReturnValue : UInt8 := 0x81

/-- The class of an alarm object (s7commplus `Ids.ALARM_DAI_CLASS_RID`). -/
def alarmClassId : UInt32 := 2681

structure AlarmSection where
  subscriptionId : UInt32
  reserved : UInt16
  /-- Each alarm object as its object-tree items. -/
  objects : List (List Item)
  deriving BEq

structure AlarmNotification where
  /-- The notification head; its item list is empty. -/
  head : Notification
  alarms : Option AlarmSection
  deriving BEq

def encodeObjects : List (List Item) → ByteArray
  | [] => ByteArray.empty
  | object :: rest => encodeItems object ++ encodeObjects rest

def AlarmSection.encode (s : AlarmSection) : ByteArray :=
  uint32BE s.subscriptionId ++ uint16BE s.reserved ++ bytes #[alarmReturnValue] ++
    encodeObjects s.objects

def AlarmNotification.encode (n : AlarmNotification) : ByteArray :=
  n.head.encode ++
    match n.alarms with
    | none => ByteArray.empty
    | some s => s.encode

/-- The next byte, or `none` at the end of the input. -/
def peekByte (cursor : Cursor) : Option UInt8 :=
  match cursor.readUInt8 with
  | .ok (value, _) => some value
  | .error _ => none

/-- Object trees while the next byte starts an object; `fuel` bounds their number. -/
def decodeAlarmObjects : Nat → Cursor → Except DecodeError (List (List Item) × Cursor)
  | 0, cursor => pure ([], cursor)
  | fuel + 1, cursor =>
    if peekByte cursor = some 0xa1 then do
      let (object, cursor) ← decodeTree cursor
      let (rest, cursor) ← decodeAlarmObjects fuel cursor
      pure (object :: rest, cursor)
    else
      pure ([], cursor)

def decodeAlarmSection (cursor : Cursor) : Except DecodeError (AlarmSection × Cursor) := do
  let (subscriptionId, cursor) ← cursor.readUInt32BE
  let (reserved, cursor) ← cursor.readUInt16BE
  let (returnValue, cursor) ← cursor.readUInt8
  if returnValue ≠ alarmReturnValue then
    throw (.invalidField (cursor.offset - 1) s!"unsupported alarm return value {returnValue}")
  let (objects, cursor) ← decodeAlarmObjects cursor.remaining cursor
  pure ({ subscriptionId, reserved, objects }, cursor)

def decodeAlarmNotification (cursor : Cursor) :
    Except DecodeError (AlarmNotification × Cursor) := do
  let (head, cursor) ← decodeNotification cursor
  if head.items ≠ [] then
    throw (.invalidField cursor.offset "alarm notification with data-change values")
  match peekByte cursor with
  | some value =>
    if value = 0 then
      pure ({ head, alarms := none }, cursor)
    else
      let (s, cursor) ← decodeAlarmSection cursor
      pure ({ head, alarms := some s }, cursor)
  | none => pure ({ head, alarms := none }, cursor)

/-! ## Round trip -/

def AlarmSection.Fits (s : AlarmSection) : Prop :=
  2 ^ 24 ≤ s.subscriptionId.toNat ∧
    ∀ object ∈ s.objects, Closes [] object ∧ ∀ item ∈ object, item.Fits

def AlarmNotification.Fits (n : AlarmNotification) : Prop :=
  n.head.Fits ∧ n.head.items = [] ∧
    match n.alarms with
    | none => True
    | some s => s.Fits

/-- The input ends, or its next byte satisfies `stop`. -/
def StopsWith (stop : UInt8 → Prop) (suffix : ByteArray) : Prop :=
  suffix = ByteArray.empty ∨ ∃ value rest, suffix = bytes #[value] ++ rest ∧ stop value

/-- What may follow an alarm notification for the decoder to stop where it ends: without
    an alarm part, the end or a zero byte; with one, anything but the start of an object. -/
def AlarmNotification.Stops (n : AlarmNotification) (suffix : ByteArray) : Prop :=
  match n.alarms with
  | none => StopsWith (· = 0) suffix
  | some _ => StopsWith (· ≠ 0xa1) suffix

theorem peekByte_append_byte (pre rest : ByteArray) (value : UInt8) :
    peekByte { data := pre ++ (bytes #[value] ++ rest), offset := pre.size } = some value := by
  simp [peekByte, Cursor.readUInt8_append_byte]

theorem peekByte_end (data : ByteArray) (offset : Nat) (h : data.size ≤ offset) :
    peekByte { data := data, offset := offset } = none := by
  simp [peekByte, Cursor.readUInt8, show ¬ offset < data.size by omega]

theorem encodeItems_start (items : List Item) (hcloses : Closes [] items) :
    ∃ rest, encodeItems items = bytes #[0xa1] ++ rest := by
  cases items with
  | nil => exact absurd hcloses (by simp [Closes])
  | cons item others =>
    cases item <;> simp [Closes, step] at hcloses
    rename_i relationId classId classFlags attributeId attributeFlags
    exact ⟨uint32BE relationId ++ Vlq.encodeUInt32 classId ++ Vlq.encodeUInt32 classFlags ++
      Vlq.encodeUInt32 attributeId ++ attributeFlagsBytes attributeId attributeFlags ++
      encodeItems others, by simp only [encodeItems, Item.encode, ByteArray.append_assoc]⟩

theorem encodeObjects_size (objects : List (List Item))
    (h : ∀ object ∈ objects, Closes [] object) :
    objects.length ≤ (encodeObjects objects).size := by
  induction objects with
  | nil => simp
  | cons object rest ih =>
    obtain ⟨tail, htail⟩ := encodeItems_start object (h object (by simp))
    have := ih (fun o ho => h o (by simp [ho]))
    have : 1 ≤ (encodeItems object).size := by rw [htail]; simp [bytes_size]
    simp only [encodeObjects, ByteArray.size_append, List.length_cons]
    omega

theorem decodeAlarmObjects_encode (objects : List (List Item))
    (hfit : ∀ object ∈ objects, Closes [] object ∧ ∀ item ∈ object, item.Fits)
    (fuel : Nat) (hfuel : objects.length ≤ fuel) (pre suffix : ByteArray)
    (hstop : StopsWith (· ≠ 0xa1) suffix) :
    decodeAlarmObjects fuel
        { data := pre ++ (encodeObjects objects ++ suffix), offset := pre.size } =
      .ok (objects,
        { data := pre ++ (encodeObjects objects ++ suffix),
          offset := pre.size + (encodeObjects objects).size }) := by
  induction objects generalizing fuel pre with
  | nil =>
    cases fuel with
    | zero => simp [decodeAlarmObjects, encodeObjects, pure, Except.pure]
    | succ fuel =>
      rw [decodeAlarmObjects]
      have hpeek : peekByte { data := pre ++ suffix, offset := pre.size } ≠ some 0xa1 := by
        rcases hstop with rfl | ⟨value, rest, rfl, hne⟩
        · rw [peekByte_end _ _ (by simp)]
          simp
        · rw [peekByte_append_byte]
          simpa using hne
      simp [hpeek, encodeObjects, pure, Except.pure]
  | cons object rest ih =>
    obtain ⟨fuel, rfl⟩ : ∃ smaller, fuel = smaller + 1 := ⟨fuel - 1, by simp at hfuel; omega⟩
    obtain ⟨hcloses, hitems⟩ := hfit object (by simp)
    obtain ⟨tail, htail⟩ := encodeItems_start object hcloses
    have hpeek : peekByte { data := pre ++ (encodeObjects (object :: rest) ++ suffix), offset := pre.size } =
        some 0xa1 := by
      simp only [encodeObjects, htail, ByteArray.append_assoc]
      exact peekByte_append_byte _ _ _
    have r1 := decodeTree_encode object hcloses hitems pre (encodeObjects rest ++ suffix)
    have r2 := ih (fun o ho => hfit o (by simp [ho])) fuel (by simp at hfuel; omega)
      (pre ++ encodeItems object)
    simp only [ByteArray.size_append, ByteArray.append_assoc] at r2
    rw [decodeAlarmObjects, hpeek]
    simp only [encodeObjects, ByteArray.append_assoc, ite_true, bind, Except.bind]
    rw [r1]
    simp only
    rw [r2]
    simp only [pure, Except.pure, ByteArray.size_append, Nat.add_assoc]

theorem uint32BE_head (value : UInt32) (h : 2 ^ 24 ≤ value.toNat) :
    ∃ first rest, uint32BE value = bytes #[first] ++ rest ∧ first ≠ 0 := by
  refine ⟨UInt8.ofNat (value.toNat / 16777216),
    ByteArray.mk #[UInt8.ofNat (value.toNat / 65536), UInt8.ofNat (value.toNat / 256),
      UInt8.ofNat value.toNat], rfl, ?_⟩
  have hlt := value.toNat_lt
  intro h0
  have h1 : (UInt8.ofNat (value.toNat / 16777216)).toNat = value.toNat / 16777216 % 2 ^ 8 := by
    simp
  rw [h0] at h1
  simp at h1
  omega

theorem decodeAlarmSection_encode (s : AlarmSection) (hfit : s.Fits) (pre suffix : ByteArray)
    (hstop : StopsWith (· ≠ 0xa1) suffix) :
    decodeAlarmSection { data := pre ++ (s.encode ++ suffix), offset := pre.size } =
      .ok (s, { data := pre ++ (s.encode ++ suffix), offset := pre.size + s.encode.size }) := by
  obtain ⟨id, reserved, objects⟩ := s
  obtain ⟨-, hobjects⟩ := hfit
  have hsize := encodeObjects_size objects (fun o ho => (hobjects o ho).1)
  have e1 := Cursor.readUInt32BE_append_uint32BE pre
    (uint16BE reserved ++ (bytes #[alarmReturnValue] ++ (encodeObjects objects ++ suffix))) id
  have e2 := Cursor.readUInt16BE_append_uint16BE (pre ++ uint32BE id)
    (bytes #[alarmReturnValue] ++ (encodeObjects objects ++ suffix)) reserved
  have e3 := Cursor.readUInt8_append_byte (pre ++ uint32BE id ++ uint16BE reserved)
    (encodeObjects objects ++ suffix) alarmReturnValue
  have e4 := decodeAlarmObjects_encode objects hobjects
    (pre.size + 4 + 2 + 1 + (encodeObjects objects).size + suffix.size - (pre.size + 4 + 2 + 1))
    (by omega) (pre ++ uint32BE id ++ uint16BE reserved ++ bytes #[alarmReturnValue]) suffix hstop
  simp only [ByteArray.size_append, ByteArray.append_assoc, uint32BE_size, uint16BE_size,
    bytes_size, List.size_toArray, List.length_cons, List.length_nil] at e2 e3 e4
  simp only [AlarmSection.encode, ByteArray.append_assoc]
  unfold decodeAlarmSection
  rw [e1]
  simp only [bind, Except.bind]
  rw [e2]
  simp only
  rw [e3]
  simp only [ne_eq, not_true_eq_false, ite_false, Cursor.remaining, ByteArray.size_append,
    uint32BE_size, uint16BE_size, bytes_size, List.size_toArray, List.length_cons,
    List.length_nil]
  rw [show pre.size + 4 + 2 + 1 = pre.size + (4 + (2 + (0 + 1))) by omega] at e4 ⊢
  rw [show pre.size + (4 + (2 + (0 + 1 + ((encodeObjects objects).size + suffix.size)))) -
      (pre.size + (4 + (2 + (0 + 1)))) =
      pre.size + 4 + 2 + 1 + (encodeObjects objects).size + suffix.size - (pre.size + 4 + 2 + 1)
      by omega]
  rw [e4]
  simp only [pure, Except.pure, ByteArray.size_append, uint32BE_size, uint16BE_size, bytes_size,
    List.size_toArray, List.length_cons, List.length_nil]
  congr 2
  simp only [Cursor.mk.injEq, true_and]
  omega

/-- Decoding an alarm notification built by `AlarmNotification.encode` returns it and
    stops right after it. -/
theorem decodeAlarmNotification_encode (n : AlarmNotification) (hfit : n.Fits)
    (pre suffix : ByteArray) (hstop : n.Stops suffix) :
    decodeAlarmNotification { data := pre ++ (n.encode ++ suffix), offset := pre.size } =
      .ok (n, { data := pre ++ (n.encode ++ suffix), offset := pre.size + n.encode.size }) := by
  obtain ⟨head, alarms⟩ := n
  obtain ⟨hhead, hitems, hsection⟩ := hfit
  simp only at hhead hitems hsection
  cases alarms with
  | none =>
    have r1 := decodeNotification_encode head hhead pre suffix
    simp only [AlarmNotification.encode, ByteArray.append_empty]
    unfold decodeAlarmNotification
    rw [r1]
    simp only [bind, Except.bind, hitems, ne_eq, not_true_eq_false, ite_false]
    have hstop' : StopsWith (· = 0) suffix := hstop
    rcases hstop' with rfl | ⟨value, rest, rfl, h0⟩
    · rw [peekByte_end _ _ (by simp)]
      simp [pure, Except.pure]
    · have hp := peekByte_append_byte (pre ++ head.encode) rest value
      simp only [ByteArray.size_append, ByteArray.append_assoc] at hp
      rw [hp]
      simp [h0, pure, Except.pure, ByteArray.append_assoc]
  | some s =>
    have hstop' : StopsWith (· ≠ 0xa1) suffix := hstop
    have r1 := decodeNotification_encode head hhead pre (s.encode ++ suffix)
    have r2 := decodeAlarmSection_encode s hsection (pre ++ head.encode) suffix hstop'
    simp only [ByteArray.size_append, ByteArray.append_assoc] at r2
    obtain ⟨first, rest, hsplit, hne⟩ := uint32BE_head s.subscriptionId hsection.1
    have hpeek : peekByte { data := pre ++ (head.encode ++ (s.encode ++ suffix)), offset := pre.size + head.encode.size } =
        some first := by
      have := peekByte_append_byte (pre ++ head.encode)
        (rest ++ uint16BE s.reserved ++ bytes #[alarmReturnValue] ++ encodeObjects s.objects ++
          suffix) first
      simp only [ByteArray.size_append, ByteArray.append_assoc] at this
      simp only [AlarmSection.encode, hsplit, ByteArray.append_assoc]
      exact this
    simp only [AlarmNotification.encode, ByteArray.append_assoc]
    unfold decodeAlarmNotification
    rw [r1]
    simp only [bind, Except.bind, hitems, ne_eq, not_true_eq_false, ite_false]
    rw [hpeek]
    simp only [hne, ite_false]
    rw [r2]
    simp only [pure, Except.pure, ByteArray.size_append, Nat.add_assoc]

/-! ## Canonical form -/

/-- Object trees back to back, each closing and in an accepted form. -/
def ObjectsForm : List (List Item) → ByteArray → Prop
  | [], input => input = ByteArray.empty
  | object :: rest, input => ∃ first others, input = first ++ others ∧
      Closes [] object ∧ ItemsForm object first ∧ ObjectsForm rest others

def AlarmSection.Form (s : AlarmSection) (input : ByteArray) : Prop :=
  ∃ objectBytes, input = uint32BE s.subscriptionId ++ uint16BE s.reserved ++
    bytes #[alarmReturnValue] ++ objectBytes ∧ ObjectsForm s.objects objectBytes

/-- The bytes `decodeAlarmNotification` accepts: a notification head without values and,
    optionally, the alarm part. -/
def AlarmNotification.Form (n : AlarmNotification) (input : ByteArray) : Prop :=
  ∃ headBytes sectionBytes, input = headBytes ++ sectionBytes ∧ n.head.Form headBytes ∧
    n.head.items = [] ∧
    match n.alarms with
    | none => sectionBytes = ByteArray.empty
    | some s => s.Form sectionBytes

theorem decodeAlarmObjects_canonical (fuel : Nat) (cursor next : Cursor)
    (objects : List (List Item)) (h : decodeAlarmObjects fuel cursor = .ok (objects, next)) :
    next.data = cursor.data ∧ cursor.offset ≤ next.offset ∧
      ObjectsForm objects (cursor.data.extract cursor.offset next.offset) := by
  induction fuel generalizing cursor next objects with
  | zero =>
    simp only [decodeAlarmObjects, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, Nat.le_refl _, extract_self _ _⟩
  | succ fuel ih =>
    rw [decodeAlarmObjects] at h
    split at h
    · simp only [bind, Except.bind] at h
      split at h
      · contradiction
      · rename_i _ r1 h1
        split at h
        · contradiction
        · rename_i _ r2 h2
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hd1, hle1, hcloses, hf1⟩ := decodeTree_canonical _ _ _ h1
          obtain ⟨hd2, hle2, hf2⟩ := ih _ _ _ h2
          rw [hd1] at hf2
          refine ⟨by rw [hd2, hd1], by omega, _, _, ?_, hcloses, hf1, hf2⟩
          rw [ByteArray.extract_append_extract_of_le _ hle1 hle2]
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, Nat.le_refl _, extract_self _ _⟩

theorem decodeAlarmSection_canonical (cursor next : Cursor) (s : AlarmSection)
    (h : decodeAlarmSection cursor = .ok (s, next)) :
    next.data = cursor.data ∧ cursor.offset ≤ next.offset ∧
      s.Form (cursor.data.extract cursor.offset next.offset) := by
  simp only [decodeAlarmSection, bind, Except.bind] at h
  split at h
  · contradiction
  · rename_i _ r1 h1
    obtain ⟨-, x1, n1⟩ := readUInt32BE_value _ _ _ h1
    split at h
    · contradiction
    · rename_i _ r2 h2
      rw [n1] at h2
      obtain ⟨-, x2, n2⟩ := readUInt16BE_extract _ _ _ h2
      split at h
      · contradiction
      · rename_i _ r3 h3
        rw [n2] at h3
        obtain ⟨-, x3, n3⟩ := readUInt8_extract _ _ _ h3
        split at h
        · simp [throw, throwThe, MonadExceptOf.throw] at h
        · rename_i hrv
          simp only [ne_eq, Decidable.not_not] at hrv
          split at h
          · contradiction
          · rename_i _ r4 h4
            simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            rw [n3] at h4
            obtain ⟨hd4, hle4, hf4⟩ := decodeAlarmObjects_canonical _ _ _ _ h4
            simp only at x2 x3 hd4 hle4 hf4
            refine ⟨hd4, by omega, _, ?_, hf4⟩
            simp only
            rw [x1, x2, ← hrv, x3,
              ByteArray.extract_append_extract_of_le _ (by omega) (by omega),
              ByteArray.extract_append_extract_of_le _ (by omega) (by omega),
              ByteArray.extract_append_extract_of_le _ (by omega) hle4]

theorem decodeAlarmNotification_canonical (cursor next : Cursor) (n : AlarmNotification)
    (h : decodeAlarmNotification cursor = .ok (n, next)) :
    next.data = cursor.data ∧ cursor.offset ≤ next.offset ∧
      n.Form (cursor.data.extract cursor.offset next.offset) := by
  simp only [decodeAlarmNotification, bind, Except.bind] at h
  split at h
  · contradiction
  · rename_i _ r1 h1
    obtain ⟨hd1, hle1, hf1⟩ := decodeNotification_canonical _ _ _ h1
    split at h
    · simp [throw, throwThe, MonadExceptOf.throw] at h
    · rename_i hitems
      simp only [ne_eq, Decidable.not_not] at hitems
      split at h
      · split at h
        · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨hd1, hle1, _, ByteArray.empty, by simp, hf1, hitems, rfl⟩
        · split at h
          · contradiction
          · rename_i _ r2 h2
            simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨hd2, hle2, hf2⟩ := decodeAlarmSection_canonical _ _ _ h2
            rw [hd1] at hf2
            refine ⟨by rw [hd2, hd1], by omega, _, _, ?_, hf1, hitems, hf2⟩
            rw [ByteArray.extract_append_extract_of_le _ hle1 hle2]
      · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨hd1, hle1, _, ByteArray.empty, by simp, hf1, hitems, rfl⟩

end LeanS7CommPlus
