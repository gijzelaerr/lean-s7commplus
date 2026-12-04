import LeanS7CommPlus.VlqSigned

/-!
# VLQ assurance: exact lengths, minimality and the exact accepted sets

Further properties of the encoders and decoders in `LeanS7CommPlus.Vlq` and
`LeanS7CommPlus.VlqSigned`:

- the exact number of bytes each encoder emits, as a closed-form function of the
  value;
- the unsigned encoders are shortest; the signed encoders are shortest except at
  `-64 * 128 ^ k`, which the Python reference (`s7commplus/vlq.py`) encodes with
  one group more than it needs because it compares the absolute value with
  `0x40 << 7k` (`-64` is `ff 40`, although `40` decodes to -64, and `-2^55` takes the
  nine-byte form, although eight groups hold it);
- the exact set of byte strings each decoder accepts for a value (every group form
  whose groups hold the value, and for 64 bits also the nine-byte form), so the
  decoders accept over-long forms such as `80 00` for 0;
- an accepted input as long as the encoder's output is the encoder's output;
- the 64-bit range checks never reject anything: every accepted 64-bit input holds a
  value of the type.
-/

namespace LeanS7CommPlus.Vlq

open LeanS7

/-! ## Encoded lengths -/

/-- Bytes `encodeUInt32` emits for a value below 2^32. -/
def uint32Length (value : Nat) : Nat :=
  if value < 2 ^ 7 then 1 else if value < 2 ^ 14 then 2 else if value < 2 ^ 21 then 3
  else if value < 2 ^ 28 then 4 else 5

/-- Bytes `encodeUInt64` emits for a value below 2^64; 9 is the nine-byte form. -/
def uint64Length (value : Nat) : Nat :=
  if value < 2 ^ 7 then 1 else if value < 2 ^ 14 then 2 else if value < 2 ^ 21 then 3
  else if value < 2 ^ 28 then 4 else if value < 2 ^ 35 then 5 else if value < 2 ^ 42 then 6
  else if value < 2 ^ 49 then 7 else if value < 2 ^ 56 then 8 else 9

/-- Bytes `encodeInt32` emits: the fewest groups with `|value| < 64 * 128 ^ (n - 1)`. -/
def int32Length (value : Int) : Nat :=
  if -2 ^ 6 < value ∧ value < 2 ^ 6 then 1 else if -2 ^ 13 < value ∧ value < 2 ^ 13 then 2
  else if -2 ^ 20 < value ∧ value < 2 ^ 20 then 3
  else if -2 ^ 27 < value ∧ value < 2 ^ 27 then 4 else 5

/-- Bytes `encodeInt64` emits; 9 is the nine-byte form. -/
def int64Length (value : Int) : Nat :=
  if -2 ^ 6 < value ∧ value < 2 ^ 6 then 1 else if -2 ^ 13 < value ∧ value < 2 ^ 13 then 2
  else if -2 ^ 20 < value ∧ value < 2 ^ 20 then 3
  else if -2 ^ 27 < value ∧ value < 2 ^ 27 then 4
  else if -2 ^ 34 < value ∧ value < 2 ^ 34 then 5
  else if -2 ^ 41 < value ∧ value < 2 ^ 41 then 6
  else if -2 ^ 48 < value ∧ value < 2 ^ 48 then 7
  else if -2 ^ 55 < value ∧ value < 2 ^ 55 then 8 else 9

theorem groups_lt_pow (value : Nat) : value < 128 ^ (groups value).length := by
  have h := foldl_lt (groups value).reverse (fun g hg => groups_lt value g (by simpa using hg))
  rwa [foldl_groups, List.length_reverse] at h

theorem groups_length_pos (value : Nat) : 1 ≤ (groups value).length := by
  have := groups_ne_nil value
  cases h : groups value with
  | nil => exact absurd h this
  | cons _ _ => simp

theorem groups_length_lower (value : Nat) :
    (groups value).length = 1 ∨ 128 ^ ((groups value).length - 1) ≤ value := by
  induction value using Nat.strongRecOn with
  | _ value ih =>
    rw [groups]
    split
    · simp
    · rename_i hge
      right
      simp only [List.length_cons, Nat.add_sub_cancel]
      have hpos := groups_length_pos (value / 128)
      rcases ih (value / 128) (by omega) with h | h
      · rw [h]; omega
      · rw [show (groups (value / 128)).length = ((groups (value / 128)).length - 1) + 1 by omega,
          Nat.pow_succ]
        generalize 128 ^ ((groups (value / 128)).length - 1) = power at h ⊢
        omega

/-- The minimal encoding of a number has `n` bytes exactly when the number needs
    `n` groups. -/
theorem encodeNat_size_eq (value n : Nat) (hn : 1 ≤ n) (hlow : n = 1 ∨ 128 ^ (n - 1) ≤ value)
    (hhigh : value < 128 ^ n) : (encodeNat value).size = n := by
  rw [encodeNat_size]
  have hpos := groups_length_pos value
  have hlt := groups_lt_pow value
  have hge := groups_length_lower value
  generalize (groups value).length = length at hpos hlt hge ⊢
  rcases Nat.lt_trichotomy length n with h | h | h
  · rcases hlow with rfl | hlow
    · omega
    · have := Nat.pow_le_pow_right (show 0 < 128 by decide) (show length ≤ n - 1 by omega)
      omega
  · exact h
  · rcases hge with rfl | hge
    · omega
    · have := Nat.pow_le_pow_right (show 0 < 128 by decide) (show n ≤ length - 1 by omega)
      omega

theorem uint32Length_le (value : Nat) : 1 ≤ uint32Length value ∧ uint32Length value ≤ 5 := by
  unfold uint32Length
  repeat' split
  all_goals omega

theorem uint64Length_le (value : Nat) : 1 ≤ uint64Length value ∧ uint64Length value ≤ 9 := by
  unfold uint64Length
  repeat' split
  all_goals omega

theorem int32Length_le (value : Int) : 1 ≤ int32Length value ∧ int32Length value ≤ 5 := by
  unfold int32Length
  repeat' split
  all_goals omega

theorem int64Length_le (value : Int) : 1 ≤ int64Length value ∧ int64Length value ≤ 9 := by
  unfold int64Length
  repeat' split
  all_goals omega

/-- `encodeUInt32` emits exactly `uint32Length` bytes. -/
theorem encodeUInt32_size_eq (value : UInt32) :
    (encodeUInt32 value).size = uint32Length value.toNat := by
  have hlt := value.toNat_lt
  rw [encodeUInt32]
  unfold uint32Length
  repeat' split
  all_goals
    apply encodeNat_size_eq
    all_goals ((try simp only [Nat.reduceSub, Nat.reducePow, true_or]) <;> omega)

theorem encodeUInt64Long_size (value : UInt64) : (encodeUInt64Long value).size = 9 := by
  have hlt := value.toNat_lt
  have hhigh := groups_length_le (value.toNat / 256) 7 (by
    show value.toNat / 256 < 128 ^ 8
    omega)
  simp only [encodeUInt64Long, List.size_toByteArray, List.length_append, List.length_replicate,
    List.length_map, List.length_reverse, List.length_cons, List.length_nil]
  omega

/-- `encodeUInt64` emits exactly `uint64Length` bytes. -/
theorem encodeUInt64_size_eq (value : UInt64) :
    (encodeUInt64 value).size = uint64Length value.toNat := by
  have hlt := value.toNat_lt
  by_cases hsmall : value.toNat < 2 ^ 56
  · rw [show encodeUInt64 value = encodeNat value.toNat by simp [encodeUInt64, hsmall]]
    unfold uint64Length
    repeat' split
    all_goals
      first
      | omega
      | (apply encodeNat_size_eq
         all_goals ((try simp only [Nat.reduceSub, Nat.reducePow, true_or]) <;> omega))
  · rw [encodeUInt64_of_le value (by omega), encodeUInt64Long_size]
    unfold uint64Length
    repeat' split
    all_goals omega

/-- The group count the signed encoders choose, in closed form: `n` groups exactly when
    `64 * 128 ^ (n - 2) ≤ magnitude < 64 * 128 ^ (n - 1)`. -/
theorem signedCount_eq (extra magnitude n : Nat) (hn : 1 ≤ n) (hle : n ≤ extra + 1)
    (hlow : n = 1 ∨ 64 * 128 ^ (n - 2) ≤ magnitude) (hhigh : magnitude < 64 * 128 ^ (n - 1)) :
    signedCount extra magnitude = n := by
  induction extra generalizing magnitude n with
  | zero => simp [signedCount]; omega
  | succ extra ih =>
    simp only [signedCount]
    split
    · rename_i hge
      have hn2 : 2 ≤ n := by
        by_cases h1 : n = 1
        · subst h1; simp at hhigh; omega
        · omega
      have hrec := ih (magnitude / 128) (n - 1) (by omega) (by omega) (by
          rcases hlow with rfl | hlow
          · omega
          · by_cases h2 : n = 2
            · left; omega
            · right
              rw [show n - 2 = (n - 1 - 2) + 1 by omega, Nat.pow_succ] at hlow
              generalize 128 ^ (n - 1 - 2) = power at hlow ⊢
              omega)
        (by
          rw [show n - 1 = (n - 1 - 1) + 1 by omega, Nat.pow_succ] at hhigh
          generalize 128 ^ (n - 1 - 1) = power at hhigh ⊢
          omega)
      omega
    · rename_i hlt
      rcases hlow with rfl | hlow
      · rfl
      · have := Nat.one_le_two_pow (n := 7 * (n - 2))
        have hp := Nat.pow_pos (n := n - 2) (show 0 < 128 by decide)
        omega

/-- `encodeInt32` emits exactly `int32Length` bytes. -/
theorem encodeInt32_size_eq (value : Int32) :
    (encodeInt32 value).size = int32Length value.toInt := by
  have hlow := value.le_toInt
  have hhigh := value.toInt_lt
  rw [encodeInt32, encodeSignedGroups_size]
  unfold int32Length
  repeat' split
  all_goals
    apply signedCount_eq
    all_goals ((try simp only [Nat.reduceSub, Nat.reducePow, true_or]) <;> omega)

/-- `encodeInt64` emits exactly `int64Length` bytes. -/
theorem encodeInt64_size_eq (value : Int64) :
    (encodeInt64 value).size = int64Length value.toInt := by
  have hlow := value.le_toInt
  have hhigh := value.toInt_lt
  by_cases hsmall : value.toInt.natAbs < 2 ^ 55
  · rw [show encodeInt64 value = encodeSignedGroups (signedCount 7 value.toInt.natAbs) value.toInt
      by simp [encodeInt64, hsmall], encodeSignedGroups_size]
    unfold int64Length
    repeat' split
    all_goals
      first
      | omega
      | (apply signedCount_eq
         all_goals ((try simp only [Nat.reduceSub, Nat.reducePow, true_or]) <;> omega))
  · rw [encodeInt64_of_le value (by omega)]
    simp only [encodeInt64Long, List.size_toByteArray, List.length_append, List.length_map,
      List.length_reverse, groupsN_length, List.length_cons, List.length_nil]
    unfold int64Length
    repeat' split
    all_goals omega

/-- A signed 32-bit value encodes to one to five bytes. -/
theorem encodeInt32_size (value : Int32) :
    1 ≤ (encodeInt32 value).size ∧ (encodeInt32 value).size ≤ 5 := by
  rw [encodeInt32_size_eq]; exact int32Length_le _

/-- A signed 64-bit value encodes to one to nine bytes. -/
theorem encodeInt64_size (value : Int64) :
    1 ≤ (encodeInt64 value).size ∧ (encodeInt64 value).size ≤ 9 := by
  rw [encodeInt64_size_eq]; exact int64Length_le _

/-! ## Minimality -/

/-- No shorter group form holds the value: `n` groups hold an unsigned value below
    `128 ^ n`, and the encoder never uses more. -/
theorem uint32Length_minimal (value n : Nat) (hn : 1 ≤ n) (hfit : value < 128 ^ n) :
    uint32Length value ≤ n := by
  have := uint32Length_le value
  rcases (show n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ 5 ≤ n by omega) with rfl | rfl | rfl | rfl | h
  all_goals first
    | omega
    | (unfold uint32Length
       simp only [Nat.reducePow] at hfit
       repeat' split
       all_goals omega)

theorem uint64Length_minimal (value n : Nat) (hn : 1 ≤ n) (hn8 : n ≤ 8) (hfit : value < 128 ^ n) :
    uint64Length value ≤ n := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
  all_goals
    unfold uint64Length
    simp only [Nat.reducePow] at hfit
    repeat' split
    all_goals omega

/-- The signed encoders are shortest except at `-64 * 128 ^ (n - 1)`: `n` groups hold
    `-64 * 128 ^ (n - 1) ≤ value < 64 * 128 ^ (n - 1)`, and a value that fits fewer
    groups than the encoder uses is that bound. -/
theorem int32Length_shortest_except (value : Int) (n : Nat) (hn : 1 ≤ n)
    (hlt : n < int32Length value) (hlow : -64 * 128 ^ (n - 1) ≤ value)
    (hhigh : value < 64 * 128 ^ (n - 1)) : value = -64 * 128 ^ (n - 1) := by
  have := int32Length_le value
  obtain rfl | rfl | rfl | rfl : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  all_goals
    unfold int32Length at hlt
    simp only [Nat.reduceSub, Int.reducePow] at hlow hhigh ⊢
    repeat' split at hlt
    all_goals omega

theorem int64Length_shortest_except (value : Int) (n : Nat) (hn : 1 ≤ n) (hn8 : n ≤ 8)
    (hlt : n < int64Length value) (hlow : -64 * 128 ^ (n - 1) ≤ value)
    (hhigh : value < 64 * 128 ^ (n - 1)) : value = -64 * 128 ^ (n - 1) := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
  all_goals
    unfold int64Length at hlt
    simp only [Nat.reduceSub, Int.reducePow] at hlow hhigh ⊢
    repeat' split at hlt
    all_goals omega


/-! ## Signed values fit the groups that carry them -/

theorem signedOf_bounds (unsigned width : Nat) (h : unsigned < width) :
    -(width : Int) ≤ 2 * signedOf unsigned width ∧ 2 * signedOf unsigned width < width := by
  unfold signedOf
  split <;> omega

theorem pow_pred (count : Nat) (hcount : 1 ≤ count) : 128 ^ count = 128 * 128 ^ (count - 1) := by
  rw [← Nat.pow_succ']; congr 1; omega

/-- The value of `count` groups read as two's complement lies in
    `[-64 * 128 ^ (count - 1), 64 * 128 ^ (count - 1))`. -/
theorem signedOf_fits (unsigned count : Nat) (hcount : 1 ≤ count) (h : unsigned < 128 ^ count) :
    -64 * 128 ^ (count - 1) ≤ signedOf unsigned (128 ^ count) ∧
      signedOf unsigned (128 ^ count) < 64 * 128 ^ (count - 1) := by
  have hb := signedOf_bounds unsigned (128 ^ count) h
  generalize signedOf unsigned (128 ^ count) = s at hb ⊢
  rw [pow_pred count hcount] at hb
  have e : ((128 ^ (count - 1) : Nat) : Int) = (128 : Int) ^ (count - 1) := by simp
  rw [← e]
  generalize 128 ^ (count - 1) = power at hb ⊢
  omega

/-- Reading back `count` groups of the two's-complement pattern of any value that `count`
    groups hold recovers the value; unlike `signedOf_pattern` this includes the lower
    bound `-64 * 128 ^ (count - 1)`. -/
theorem signedOf_pattern_fits (count : Nat) (value : Int) (hcount : 1 ≤ count)
    (hlow : -64 * 128 ^ (count - 1) ≤ value) (hhigh : value < 64 * 128 ^ (count - 1)) :
    signedOf (value % (128 ^ count : Nat)).toNat (128 ^ count) = value := by
  have e : ((128 ^ (count - 1) : Nat) : Int) = (128 : Int) ^ (count - 1) := by simp
  rw [← e] at hlow hhigh
  have hP := Nat.pow_pos (n := count - 1) (show 0 < 128 by decide)
  rw [pow_pred count hcount]
  generalize 128 ^ (count - 1) = power at hlow hhigh hP ⊢
  unfold signedOf
  rcases Int.lt_or_le value 0 with hneg | hnonneg
  · have hmod : value % ((128 * power : Nat) : Int) = value + ((128 * power : Nat) : Int) := by
      rw [← Int.add_emod_right]
      apply Int.emod_eq_of_lt <;> omega
    rw [hmod]
    split <;> omega
  · have hmod : value % ((128 * power : Nat) : Int) = value := by
      apply Int.emod_eq_of_lt <;> omega
    rw [hmod]
    split <;> omega

/-- An accepted signed 32-bit VLQ of `count` bytes holds a value that `count` groups hold. -/
theorem decodeInt32_fits (cursor next : Cursor) (value : Int32)
    (h : decodeInt32 cursor = .ok (value, next)) :
    ∃ count, 1 ≤ count ∧ count ≤ 5 ∧ next.offset = cursor.offset + count ∧
      -64 * 128 ^ (count - 1) ≤ value.toInt ∧ value.toInt < 64 * 128 ^ (count - 1) := by
  simp only [decodeInt32, bind, Except.bind] at h
  split at h
  · contradiction
  · rename_i read result hread
    split at h
    · rename_i hrange
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨-, gs, hne, hgs, hlen, hoff, -, hval⟩ := readGroups_bytes _ _ _ _ _ hread
      have hpos : 1 ≤ gs.length := by
        cases gs with
        | nil => exact absurd rfl hne
        | cons _ _ => simp
      have hlt : result.fst < 128 ^ gs.length := by rw [hval]; exact foldl_lt gs hgs
      refine ⟨gs.length, hpos, hlen, hoff, ?_⟩
      rw [Int32.toInt_ofInt_of_le hrange.1 hrange.2, hoff,
        show cursor.offset + gs.length - cursor.offset = gs.length by omega]
      exact signedOf_fits _ _ hpos hlt
    · simp [throw, throwThe, MonadExceptOf.throw] at h

/-- An accepted signed 64-bit VLQ is either `count` groups, one to eight, holding a value
    that `count` groups hold, or the nine-byte form. -/
theorem decodeInt64_fits (cursor next : Cursor) (value : Int64)
    (h : decodeInt64 cursor = .ok (value, next)) :
    (∃ count, 1 ≤ count ∧ count ≤ 8 ∧ next.offset = cursor.offset + count ∧
        -64 * 128 ^ (count - 1) ≤ value.toInt ∧ value.toInt < 64 * 128 ^ (count - 1)) ∨
      next.offset = cursor.offset + 9 := by
  simp only [decodeInt64, bind, Except.bind] at h
  split at h
  · contradiction
  · rename_i read result hread
    obtain ⟨-, hcases⟩ := readGroupsThenByte_bytes _ _ _ _ _ hread
    rcases hcases with ⟨gs, hne, hgs, hlen, hoff, -, hval⟩ | ⟨gs, last, hgs, hlen, hoff, -, hval⟩
    · simp only [hoff, Nat.add_sub_cancel_left, show gs.length ≠ 9 by omega, ite_false] at h
      split at h
      · rename_i hrange
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hpos : 1 ≤ gs.length := by
          cases gs with
          | nil => exact absurd rfl hne
          | cons _ _ => simp
        have hlt : result.fst < 128 ^ gs.length := by rw [hval]; exact foldl_lt gs hgs
        refine Or.inl ⟨gs.length, hpos, hlen, hoff, ?_⟩
        rw [Int64.toInt_ofInt_of_le hrange.1 hrange.2]
        exact signedOf_fits _ _ hpos hlt
      · simp [throw, throwThe, MonadExceptOf.throw] at h
    · simp only [hoff, show cursor.offset + 8 + 1 - cursor.offset = 9 by omega, ite_true] at h
      split at h
      · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact Or.inr (by omega)
      · simp [throw, throwThe, MonadExceptOf.throw] at h

/-! ## Signed acceptance over the exact range -/

/-- The decoder accepts `count` groups, up to five, of every value that `count` groups
    hold, including `-64 * 128 ^ (count - 1)` (`40` for -64). -/
theorem decodeInt32_encodeSignedGroups_fits (count : Nat) (value : Int32) (hcount : 1 ≤ count)
    (hle : count ≤ 5) (hlow : -64 * 128 ^ (count - 1) ≤ value.toInt)
    (hhigh : value.toInt < 64 * 128 ^ (count - 1)) (pre suffix : ByteArray) :
    decodeInt32 { data := pre ++ (encodeSignedGroups count value.toInt ++ suffix), offset := pre.size } =
      .ok (value,
        { data := pre ++ (encodeSignedGroups count value.toInt ++ suffix),
          offset := pre.size + count }) := by
  have hl := value.le_toInt
  have hh := value.toInt_lt
  unfold decodeInt32
  rw [readGroups_encodeSignedGroups count 5 value.toInt hcount hle]
  simp only [bind, Except.bind, show pre.size + count - pre.size = count by omega,
    signedOf_pattern_fits count value.toInt hcount hlow hhigh]
  rw [ite_eq_left ⟨hl, hh⟩]
  simp [pure, Except.pure, Int32.ofInt_toInt]

/-- The decoder accepts `count` groups, up to eight, of every value that `count` groups
    hold, including `-64 * 128 ^ (count - 1)`. -/
theorem decodeInt64_encodeSignedGroups_fits (count : Nat) (value : Int64) (hcount : 1 ≤ count)
    (hle : count ≤ 8) (hlow : -64 * 128 ^ (count - 1) ≤ value.toInt)
    (hhigh : value.toInt < 64 * 128 ^ (count - 1)) (pre suffix : ByteArray) :
    decodeInt64 { data := pre ++ (encodeSignedGroups count value.toInt ++ suffix), offset := pre.size } =
      .ok (value,
        { data := pre ++ (encodeSignedGroups count value.toInt ++ suffix),
          offset := pre.size + count }) := by
  have hl := value.le_toInt
  have hh := value.toInt_lt
  unfold decodeInt64
  have hread := readGroupsThenByte_encodeGroups
    (groupsN count (value.toInt % (128 ^ count : Nat)).toNat).reverse
    (by
      obtain ⟨rest, hrest⟩ : ∃ rest, count = rest + 1 := ⟨count - 1, by omega⟩
      subst hrest
      simp [groupsN])
    (fun g hg => groupsN_lt _ _ g (by simpa using hg)) 8 0
    (by simp [groupsN_length]; omega) pre suffix
  rw [foldl_groupsN, Nat.mod_eq_of_lt (pattern_lt count value.toInt)] at hread
  simp only [List.length_reverse, groupsN_length] at hread
  rw [show encodeSignedGroups count value.toInt =
    (encodeGroups (groupsN count (value.toInt % (128 ^ count : Nat)).toNat).reverse).toByteArray
    from rfl, hread]
  simp only [bind, Except.bind, show pre.size + count - pre.size = count by omega,
    show count ≠ 9 by omega, ite_false, signedOf_pattern_fits count value.toInt hcount hlow hhigh]
  rw [ite_eq_left ⟨hl, hh⟩]
  simp [pure, Except.pure, Int64.ofInt_toInt]

/-! ## Unsigned 64-bit: the short form has at most eight groups -/

/-- `decodeUInt64_canonical` with the bound on the short form: leading zero groups and
    the minimal groups together are at most eight bytes. -/
theorem decodeUInt64_canonical_bounded (cursor next : Cursor) (value : UInt64)
    (h : decodeUInt64 cursor = .ok (value, next)) :
    next.data = cursor.data ∧
      ((∃ zeros, zeros + (groups value.toNat).length ≤ 8 ∧
          next.offset = cursor.offset + zeros + (groups value.toNat).length ∧
          cursor.data.extract cursor.offset next.offset = encodeNatPadded zeros value.toNat) ∨
        (next.offset = cursor.offset + 9 ∧
          cursor.data.extract cursor.offset next.offset = encodeUInt64Long value)) := by
  have hcanon := decodeUInt64_canonical _ _ _ h
  simp only [decodeUInt64, bind, Except.bind] at h
  split at h
  · contradiction
  · rename_i read result hread
    split at h
    · rename_i hrange
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hval64 : (UInt64.ofNat result.fst).toNat = result.fst := by
        rw [UInt64.toNat_ofNat']
        exact Nat.mod_eq_of_lt hrange
      obtain ⟨hdata, hcases⟩ := readGroupsThenByte_bytes _ _ _ _ _ hread
      refine ⟨hdata, ?_⟩
      rcases hcases with ⟨gs, hne, hgs, hlen, hoff, hext, hval⟩ |
          ⟨gs, last, hgs, hlen, hoff, hext, hval⟩
      · left
        obtain ⟨zeros, hz⟩ := groups_normal_form gs hne hgs
        have hl := congrArg List.length hz
        simp only [List.length_append, List.length_replicate, List.length_reverse] at hl
        rw [← hval] at hl
        refine ⟨zeros, by rw [hval64]; omega, by rw [hval64]; omega, ?_⟩
        rw [hext, hz, ← hval, encodeGroups_replicate_append _ _ (by
          simpa using groups_ne_nil result.fst), List.toByteArray_append, hval64]
        rfl
      · right
        refine ⟨by omega, ?_⟩
        rcases hcanon with ⟨-, -, ⟨zeros, hpad⟩ | hlong⟩
        · -- The short-form reading of nine bytes is impossible: its last byte would end
          -- the value after eight groups, so redo the long-form argument.
          have hlast := last.toNat_lt
          have hne : gs ≠ [] := by
            intro hnil
            simp [hnil] at hlen
          obtain ⟨zeros', hz⟩ := groups_normal_form gs hne hgs
          have hdiv : result.fst / 256 =
              gs.foldl (fun accumulator group => accumulator * 128 + group) 0 := by
            rw [hval]; omega
          have hmod : result.fst % 256 = last.toNat := by
            rw [hval]; omega
          have hzeros : 8 - (groups (result.fst / 256)).reverse.length = zeros' := by
            have := congrArg List.length hz
            simp only [List.length_append, List.length_replicate, List.length_reverse] at this
            rw [List.length_reverse, hdiv]
            omega
          have hgs' : gs.map (fun group => UInt8.ofNat (group + 128)) =
              List.replicate zeros' (0x80 : UInt8) ++
                (groups (result.fst / 256)).reverse.map (fun group => UInt8.ofNat (group + 128)) := by
            conv => lhs; rw [hz]
            rw [hdiv, List.map_append, List.map_replicate]
            rfl
          rw [hext, encodeUInt64Long]
          simp only [hval64]
          rw [hzeros, hmod, UInt8.ofNat_toNat, hgs']
        · exact hlong
    · simp [throw, throwThe, MonadExceptOf.throw] at h

/-! ## Exact accepted sets

Each decoder consumes exactly `bytes`, inside arbitrary surrounding bytes, if and only if
`bytes` is one of the forms below: every group form whose groups hold the value (up to
five groups for 32 bits, eight for 64 bits), and for 64 bits also the nine-byte form of
every value. With `decode*_canonical` (every accepted read consumes one of these), this
is the exact accepted set. -/

theorem extract_middle (pre input suffix : ByteArray) :
    (pre ++ (input ++ suffix)).extract pre.size (pre.size + input.size) = input := by
  have h := ByteArray.extract_append_size_add (a := pre) (b := input ++ suffix) (i := 0)
    (j := input.size)
  rw [Nat.add_zero] at h
  rw [h]
  exact ByteArray.extract_append_eq_left rfl

theorem decodeUInt32_eq_ok_iff (pre input suffix : ByteArray) (value : UInt32) :
    decodeUInt32 { data := pre ++ (input ++ suffix), offset := pre.size } =
        .ok (value, { data := pre ++ (input ++ suffix), offset := pre.size + input.size }) ↔
      ∃ zeros, zeros + (groups value.toNat).length ≤ 5 ∧
        input = encodeNatPadded zeros value.toNat := by
  constructor
  · intro h
    obtain ⟨-, hle, zeros, hext⟩ := decodeUInt32_canonical _ _ _ h
    dsimp only at hle hext
    rw [extract_middle] at hext
    have hsize := congrArg ByteArray.size hext
    simp only [ByteArray.size_append, List.size_toByteArray, List.length_replicate, encodeUInt32,
      encodeNat_size] at hsize
    exact ⟨zeros, by omega, hext⟩
  · rintro ⟨zeros, hfit, rfl⟩
    exact decodeUInt32_encodeNatPadded zeros value hfit pre suffix

theorem decodeUInt64_eq_ok_iff (pre input suffix : ByteArray) (value : UInt64) :
    decodeUInt64 { data := pre ++ (input ++ suffix), offset := pre.size } =
        .ok (value, { data := pre ++ (input ++ suffix), offset := pre.size + input.size }) ↔
      (∃ zeros, zeros + (groups value.toNat).length ≤ 8 ∧
          input = encodeNatPadded zeros value.toNat) ∨
        input = encodeUInt64Long value := by
  constructor
  · intro h
    obtain ⟨-, hcases⟩ := decodeUInt64_canonical_bounded _ _ _ h
    dsimp only at hcases
    rw [extract_middle] at hcases
    rcases hcases with ⟨zeros, hfit, -, hext⟩ | ⟨-, hext⟩
    · exact Or.inl ⟨zeros, hfit, hext⟩
    · exact Or.inr hext
  · rintro (⟨zeros, hfit, rfl⟩ | rfl)
    · exact decodeUInt64_encodeNatPadded zeros value hfit pre suffix
    · exact decodeUInt64_encodeUInt64Long value pre suffix

theorem decodeInt32_eq_ok_iff (pre input suffix : ByteArray) (value : Int32) :
    decodeInt32 { data := pre ++ (input ++ suffix), offset := pre.size } =
        .ok (value, { data := pre ++ (input ++ suffix), offset := pre.size + input.size }) ↔
      ∃ count, 1 ≤ count ∧ count ≤ 5 ∧ -64 * 128 ^ (count - 1) ≤ value.toInt ∧
        value.toInt < 64 * 128 ^ (count - 1) ∧ input = encodeSignedGroups count value.toInt := by
  constructor
  · intro h
    obtain ⟨-, count', -, -, hoff', hext⟩ := decodeInt32_canonical _ _ _ h
    obtain ⟨count, hpos, hle, hoff, hlow, hhigh⟩ := decodeInt32_fits _ _ _ h
    dsimp only at hoff' hext hoff
    have hc : count' = count := by omega
    subst hc
    rw [extract_middle] at hext
    exact ⟨count', hpos, hle, hlow, hhigh, hext⟩
  · rintro ⟨count, hpos, hle, hlow, hhigh, rfl⟩
    rw [encodeSignedGroups_size]
    exact decodeInt32_encodeSignedGroups_fits count value hpos hle hlow hhigh pre suffix

theorem decodeInt64_eq_ok_iff (pre input suffix : ByteArray) (value : Int64) :
    decodeInt64 { data := pre ++ (input ++ suffix), offset := pre.size } =
        .ok (value, { data := pre ++ (input ++ suffix), offset := pre.size + input.size }) ↔
      (∃ count, 1 ≤ count ∧ count ≤ 8 ∧ -64 * 128 ^ (count - 1) ≤ value.toInt ∧
          value.toInt < 64 * 128 ^ (count - 1) ∧ input = encodeSignedGroups count value.toInt) ∨
        input = encodeInt64Long value := by
  constructor
  · intro h
    obtain ⟨-, hcanon⟩ := decodeInt64_canonical _ _ _ h
    have hfits := decodeInt64_fits _ _ _ h
    dsimp only at hcanon hfits
    rw [extract_middle] at hcanon
    rcases hcanon with ⟨count', -, hle', hoff', hext⟩ | ⟨hoff', hext⟩ <;>
      rcases hfits with ⟨count, hpos, hle, hoff, hlow, hhigh⟩ | hoff
    · have hc : count' = count := by omega
      subst hc
      exact Or.inl ⟨count', hpos, hle, hlow, hhigh, hext⟩
    · omega
    · omega
    · exact Or.inr hext
  · rintro (⟨count, hpos, hle, hlow, hhigh, rfl⟩ | rfl)
    · rw [encodeSignedGroups_size]
      exact decodeInt64_encodeSignedGroups_fits count value hpos hle hlow hhigh pre suffix
    · exact decodeInt64_encodeInt64Long value pre suffix

/-! ## Canonical at the encoder's length

An accepted input exactly as long as the encoder's output is the encoder's output; the
longer accepted forms are characterised above. -/

theorem decodeUInt32_canonical_of_size (cursor next : Cursor) (value : UInt32)
    (h : decodeUInt32 cursor = .ok (value, next))
    (hsize : next.offset = cursor.offset + (encodeUInt32 value).size) :
    cursor.data.extract cursor.offset next.offset = encodeUInt32 value := by
  obtain ⟨-, -, zeros, hext⟩ := decodeUInt32_canonical _ _ _ h
  have hs := congrArg ByteArray.size hext
  simp only [ByteArray.size_extract, ByteArray.size_append, List.size_toByteArray,
    List.length_replicate] at hs
  have hz : zeros = 0 := by omega
  rw [hext, hz]
  rfl

theorem decodeUInt64_canonical_of_size (cursor next : Cursor) (value : UInt64)
    (h : decodeUInt64 cursor = .ok (value, next))
    (hsize : next.offset = cursor.offset + (encodeUInt64 value).size) :
    cursor.data.extract cursor.offset next.offset = encodeUInt64 value := by
  have hlt := groups_lt_pow value.toNat
  obtain ⟨-, hcases⟩ := decodeUInt64_canonical_bounded _ _ _ h
  rcases hcases with ⟨zeros, hfit, hoff, hext⟩ | ⟨hoff, hext⟩
  · have hsmall : value.toNat < 2 ^ 56 := by
      have := Nat.pow_le_pow_right (show 0 < 128 by decide) (show (groups value.toNat).length ≤ 8 by omega)
      simp only [Nat.reducePow] at this
      omega
    have henc : encodeUInt64 value = encodeNat value.toNat := by simp [encodeUInt64, hsmall]
    rw [henc, encodeNat_size] at hsize
    have hz : zeros = 0 := by omega
    rw [hext, henc, hz]
    rfl
  · have h9 : (encodeUInt64 value).size = 9 := by omega
    have hlarge : 2 ^ 56 ≤ value.toNat := by
      rw [encodeUInt64_size_eq] at h9
      unfold uint64Length at h9
      repeat' split at h9
      all_goals omega
    rw [hext, encodeUInt64_of_le value hlarge]

theorem decodeInt32_canonical_of_size (cursor next : Cursor) (value : Int32)
    (h : decodeInt32 cursor = .ok (value, next))
    (hsize : next.offset = cursor.offset + (encodeInt32 value).size) :
    cursor.data.extract cursor.offset next.offset = encodeInt32 value := by
  obtain ⟨-, count, -, -, hoff, hext⟩ := decodeInt32_canonical _ _ _ h
  rw [encodeInt32, encodeSignedGroups_size] at hsize
  have hc : count = signedCount 4 value.toInt.natAbs := by omega
  rw [hext, hc]
  rfl

theorem decodeInt64_canonical_of_size (cursor next : Cursor) (value : Int64)
    (h : decodeInt64 cursor = .ok (value, next))
    (hsize : next.offset = cursor.offset + (encodeInt64 value).size) :
    cursor.data.extract cursor.offset next.offset = encodeInt64 value := by
  obtain ⟨-, hcases⟩ := decodeInt64_canonical _ _ _ h
  by_cases hsmall : value.toInt.natAbs < 2 ^ 55
  · have henc : encodeInt64 value =
        encodeSignedGroups (signedCount 7 value.toInt.natAbs) value.toInt := by
      simp [encodeInt64, hsmall]
    have hle := signedCount_le 7 value.toInt.natAbs
    rw [henc, encodeSignedGroups_size] at hsize
    rcases hcases with ⟨count, -, -, hoff, hext⟩ | ⟨hoff, -⟩
    · have hc : count = signedCount 7 value.toInt.natAbs := by omega
      rw [hext, hc, henc]
    · omega
  · have h9 : (encodeInt64 value).size = 9 := by
      rw [encodeInt64_size_eq]
      unfold int64Length
      repeat' split
      all_goals omega
    rcases hcases with ⟨count, -, hle, hoff, -⟩ | ⟨-, hext⟩
    · omega
    · rw [hext, encodeInt64_of_le value (by omega)]

/-! ## Minimality of the decoders' input

No accepted unsigned input is shorter than the encoder's output. A signed input can be
one byte shorter, exactly for `-64 * 128 ^ k`. -/

theorem decodeUInt32_minimal (cursor next : Cursor) (value : UInt32)
    (h : decodeUInt32 cursor = .ok (value, next)) :
    cursor.offset + (encodeUInt32 value).size ≤ next.offset := by
  have hadv := decodeUInt32_advances _ _ _ h
  have hpos := encodeUInt32_size value
  obtain ⟨-, -, zeros, hext⟩ := decodeUInt32_canonical _ _ _ h
  have hs := congrArg ByteArray.size hext
  simp only [ByteArray.size_extract, ByteArray.size_append, List.size_toByteArray,
    List.length_replicate] at hs
  omega

theorem decodeUInt64_minimal (cursor next : Cursor) (value : UInt64)
    (h : decodeUInt64 cursor = .ok (value, next)) :
    cursor.offset + (encodeUInt64 value).size ≤ next.offset := by
  have hlt := groups_lt_pow value.toNat
  have hbound := encodeUInt64_size value
  obtain ⟨-, hcases⟩ := decodeUInt64_canonical_bounded _ _ _ h
  rcases hcases with ⟨zeros, hfit, hoff, -⟩ | ⟨hoff, -⟩
  · have hsmall : value.toNat < 2 ^ 56 := by
      have := Nat.pow_le_pow_right (show 0 < 128 by decide) (show (groups value.toNat).length ≤ 8 by omega)
      simp only [Nat.reducePow] at this
      omega
    rw [show encodeUInt64 value = encodeNat value.toNat by simp [encodeUInt64, hsmall],
      encodeNat_size]
    omega
  · omega

/-- An accepted signed 32-bit input shorter than the encoder's output holds
    `-64 * 128 ^ k`, and is exactly one byte shorter (`40` against `ff 40` for -64). -/
theorem decodeInt32_shortest_except (cursor next : Cursor) (value : Int32)
    (h : decodeInt32 cursor = .ok (value, next))
    (hshort : next.offset < cursor.offset + (encodeInt32 value).size) :
    value.toInt = -64 * 128 ^ (next.offset - cursor.offset - 1) ∧
      (encodeInt32 value).size = next.offset - cursor.offset + 1 := by
  obtain ⟨count, hpos, hle, hoff, hlow, hhigh⟩ := decodeInt32_fits _ _ _ h
  rw [encodeInt32_size_eq] at hshort ⊢
  rw [hoff, show cursor.offset + count - cursor.offset = count by omega]
  have hv := int32Length_shortest_except value.toInt count hpos (by omega) hlow hhigh
  refine ⟨hv, ?_⟩
  rw [hv]
  have := int32Length_le value.toInt
  obtain rfl | rfl | rfl | rfl : count = 1 ∨ count = 2 ∨ count = 3 ∨ count = 4 := by omega
  all_goals decide

/-- An accepted signed 64-bit input shorter than the encoder's output holds
    `-64 * 128 ^ k` and is exactly one byte shorter; for `-2^55` that is eight groups
    against the encoder's nine-byte form. -/
theorem decodeInt64_shortest_except (cursor next : Cursor) (value : Int64)
    (h : decodeInt64 cursor = .ok (value, next))
    (hshort : next.offset < cursor.offset + (encodeInt64 value).size) :
    value.toInt = -64 * 128 ^ (next.offset - cursor.offset - 1) ∧
      (encodeInt64 value).size = next.offset - cursor.offset + 1 := by
  have hbound := encodeInt64_size value
  rcases decodeInt64_fits _ _ _ h with ⟨count, hpos, hle, hoff, hlow, hhigh⟩ | hoff
  · rw [encodeInt64_size_eq] at hshort ⊢
    rw [hoff, show cursor.offset + count - cursor.offset = count by omega]
    have hv := int64Length_shortest_except value.toInt count hpos hle (by omega) hlow hhigh
    refine ⟨hv, ?_⟩
    rw [hv]
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
        count = 1 ∨ count = 2 ∨ count = 3 ∨ count = 4 ∨ count = 5 ∨ count = 6 ∨ count = 7 ∨
          count = 8 := by omega
    all_goals decide
  · omega

/-! ## The 64-bit range checks never reject

Eight groups and a full byte hold at most 64 bits, so every input the group reader
accepts holds a value of the type: the 64-bit decoders reject only what the reader
rejects (input that ends inside the value). -/

theorem decodeUInt64_of_readGroupsThenByte (cursor next : Cursor) (unsigned : Nat)
    (h : readGroupsThenByte 8 0 cursor = .ok (unsigned, next)) :
    unsigned < 2 ^ 64 ∧ decodeUInt64 cursor = .ok (UInt64.ofNat unsigned, next) := by
  obtain ⟨-, hcases⟩ := readGroupsThenByte_bytes _ _ _ _ _ h
  have hlt : unsigned < 2 ^ 64 := by
    rcases hcases with ⟨gs, -, hgs, hlen, -, -, hval⟩ | ⟨gs, last, hgs, hlen, -, -, hval⟩
    · have h1 := foldl_lt gs hgs
      have h2 := Nat.pow_le_pow_right (show 0 < 128 by decide) hlen
      simp only [Nat.reducePow] at h2
      generalize 128 ^ gs.length = power at h1 h2
      omega
    · have h1 := foldl_lt gs hgs
      rw [hlen] at h1
      have := last.toNat_lt
      simp only [Nat.reducePow] at h1
      omega
  refine ⟨hlt, ?_⟩
  simp only [decodeUInt64, bind, Except.bind, h, hlt, ite_true, pure, Except.pure]

theorem decodeInt64_of_readGroupsThenByte (cursor next : Cursor) (unsigned : Nat)
    (h : readGroupsThenByte 8 0 cursor = .ok (unsigned, next)) :
    ∃ value, decodeInt64 cursor = .ok (value, next) := by
  obtain ⟨-, hcases⟩ := readGroupsThenByte_bytes _ _ _ _ _ h
  simp only [decodeInt64, bind, Except.bind, h]
  rcases hcases with ⟨gs, -, hgs, hlen, hoff, -, hval⟩ | ⟨gs, last, hgs, hlen, hoff, -, hval⟩
  · have hlt : unsigned < 128 ^ gs.length := by rw [hval]; exact foldl_lt gs hgs
    have hb := signedOf_bounds _ _ hlt
    have hp := Nat.pow_le_pow_right (show 0 < 128 by decide) hlen
    simp only [Nat.reducePow] at hp
    rw [hoff, show cursor.offset + gs.length - cursor.offset = gs.length by omega,
      ite_eq_right (show ¬ gs.length = 9 by omega)]
    split
    · exact ⟨_, rfl⟩
    · rename_i hrange
      exfalso
      apply hrange
      generalize signedOf unsigned (128 ^ gs.length) = s at hb ⊢
      generalize 128 ^ gs.length = power at hp hb ⊢
      omega
  · have h1 := foldl_lt gs hgs
    rw [hlen] at h1
    have := last.toNat_lt
    have hlt : unsigned < 2 ^ 64 := by simp only [Nat.reducePow] at h1; omega
    have hb := signedOf_bounds _ _ hlt
    rw [hoff, show cursor.offset + 8 + 1 - cursor.offset = 9 by omega,
      ite_eq_left (show (9 : Nat) = 9 from rfl)]
    split
    · exact ⟨_, rfl⟩
    · rename_i hrange
      exfalso
      apply hrange
      generalize signedOf unsigned (2 ^ 64) = s at hb ⊢
      simp only [Nat.reducePow] at hb
      omega

/-! ## Reads stay inside the data

`decodeUInt32_le_size` (in `IntegrityId`) covers the unsigned 32-bit decoder. -/

theorem decodeUInt64_le_size (cursor next : Cursor) (value : UInt64)
    (h : decodeUInt64 cursor = .ok (value, next)) : next.offset ≤ cursor.data.size := by
  obtain ⟨-, hcases⟩ := decodeUInt64_canonical_bounded _ _ _ h
  have hpos := groups_length_pos value.toNat
  rcases hcases with ⟨zeros, -, hoff, hext⟩ | ⟨hoff, hext⟩
  · have hs := congrArg ByteArray.size hext
    simp only [ByteArray.size_extract, encodeNatPadded, ByteArray.size_append,
      List.size_toByteArray, List.length_replicate, encodeNat_size] at hs
    omega
  · have hs := congrArg ByteArray.size hext
    simp only [ByteArray.size_extract, encodeUInt64Long_size] at hs
    omega

theorem decodeInt32_le_size (cursor next : Cursor) (value : Int32)
    (h : decodeInt32 cursor = .ok (value, next)) : next.offset ≤ cursor.data.size := by
  obtain ⟨-, count, hpos, -, hoff, hext⟩ := decodeInt32_canonical _ _ _ h
  have hs := congrArg ByteArray.size hext
  simp only [ByteArray.size_extract, encodeSignedGroups_size] at hs
  omega

theorem decodeInt64_le_size (cursor next : Cursor) (value : Int64)
    (h : decodeInt64 cursor = .ok (value, next)) : next.offset ≤ cursor.data.size := by
  obtain ⟨-, hcases⟩ := decodeInt64_canonical _ _ _ h
  rcases hcases with ⟨count, hpos, -, hoff, hext⟩ | ⟨hoff, hext⟩
  · have hs := congrArg ByteArray.size hext
    simp only [ByteArray.size_extract, encodeSignedGroups_size] at hs
    omega
  · have hs := congrArg ByteArray.size hext
    simp only [ByteArray.size_extract, encodeInt64Long, List.size_toByteArray, List.length_append,
      List.length_map, List.length_reverse, groupsN_length, List.length_cons, List.length_nil] at hs
    omega

/-! ## Witnesses: what the Python reference does at the edges -/

/-- The signed encoder spends a second byte on -64, ... -/
theorem encodeInt32_neg64 : encodeInt32 (-64) = ⟨#[0xFF, 0x40]⟩ := by decide

/-- ... although the one-byte form decodes to the same value. -/
theorem decodeInt32_neg64_short :
    decodeInt32 { data := ⟨#[0x40]⟩, offset := 0 } = .ok (-64, { data := ⟨#[0x40]⟩, offset := 1 }) :=
  rfl

/-- -2^55 takes the nine-byte form, ... -/
theorem encodeInt64_neg2pow55_size : (encodeInt64 (-36028797018963968)).size = 9 := by
  rw [encodeInt64_size_eq]; decide

/-- ... although eight groups hold it. -/
theorem decodeInt64_neg2pow55_short (pre suffix : ByteArray) :
    let input := encodeSignedGroups 8 (-36028797018963968)
    decodeInt64 { data := pre ++ (input ++ suffix), offset := pre.size } =
      .ok (-36028797018963968, { data := pre ++ (input ++ suffix), offset := pre.size + 8 }) :=
  decodeInt64_encodeSignedGroups_fits 8 (-36028797018963968) (by decide) (by decide) (by decide)
    (by decide) pre suffix

/-- Over-long forms are accepted: `80 00` is 0. -/
theorem decodeUInt32_overlong_zero :
    decodeUInt32 { data := ⟨#[0x80, 0x00]⟩, offset := 0 } =
      .ok (0, { data := ⟨#[0x80, 0x00]⟩, offset := 2 }) :=
  rfl

end LeanS7CommPlus.Vlq
