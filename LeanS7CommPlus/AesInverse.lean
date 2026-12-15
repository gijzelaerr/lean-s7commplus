import LeanS7CommPlus.Aes

/-!
# The AES inverse cipher

Decryption of one block (FIPS-197 section 5.3), written for its theorems: the inverse
S-box, InvShiftRows, InvMixColumns and the inverse round order, with proofs that
decrypting an encryption under the same round keys gives the block back, for every
round count and key schedule. Nothing in the client decrypts; these definitions exist so
that the encryption the client does is proved invertible, the structural property the
coverage plan asks for (docs/plans/coverage.md, decision 3). Equality to FIPS-197 itself
stays a known-answer boundary (`Tests.lean`).
-/

namespace LeanS7CommPlus

namespace Aes

def invSboxTable : Array UInt8 := #[
  0x52, 0x09, 0x6a, 0xd5, 0x30, 0x36, 0xa5, 0x38, 0xbf, 0x40, 0xa3, 0x9e, 0x81, 0xf3, 0xd7, 0xfb,
  0x7c, 0xe3, 0x39, 0x82, 0x9b, 0x2f, 0xff, 0x87, 0x34, 0x8e, 0x43, 0x44, 0xc4, 0xde, 0xe9, 0xcb,
  0x54, 0x7b, 0x94, 0x32, 0xa6, 0xc2, 0x23, 0x3d, 0xee, 0x4c, 0x95, 0x0b, 0x42, 0xfa, 0xc3, 0x4e,
  0x08, 0x2e, 0xa1, 0x66, 0x28, 0xd9, 0x24, 0xb2, 0x76, 0x5b, 0xa2, 0x49, 0x6d, 0x8b, 0xd1, 0x25,
  0x72, 0xf8, 0xf6, 0x64, 0x86, 0x68, 0x98, 0x16, 0xd4, 0xa4, 0x5c, 0xcc, 0x5d, 0x65, 0xb6, 0x92,
  0x6c, 0x70, 0x48, 0x50, 0xfd, 0xed, 0xb9, 0xda, 0x5e, 0x15, 0x46, 0x57, 0xa7, 0x8d, 0x9d, 0x84,
  0x90, 0xd8, 0xab, 0x00, 0x8c, 0xbc, 0xd3, 0x0a, 0xf7, 0xe4, 0x58, 0x05, 0xb8, 0xb3, 0x45, 0x06,
  0xd0, 0x2c, 0x1e, 0x8f, 0xca, 0x3f, 0x0f, 0x02, 0xc1, 0xaf, 0xbd, 0x03, 0x01, 0x13, 0x8a, 0x6b,
  0x3a, 0x91, 0x11, 0x41, 0x4f, 0x67, 0xdc, 0xea, 0x97, 0xf2, 0xcf, 0xce, 0xf0, 0xb4, 0xe6, 0x73,
  0x96, 0xac, 0x74, 0x22, 0xe7, 0xad, 0x35, 0x85, 0xe2, 0xf9, 0x37, 0xe8, 0x1c, 0x75, 0xdf, 0x6e,
  0x47, 0xf1, 0x1a, 0x71, 0x1d, 0x29, 0xc5, 0x89, 0x6f, 0xb7, 0x62, 0x0e, 0xaa, 0x18, 0xbe, 0x1b,
  0xfc, 0x56, 0x3e, 0x4b, 0xc6, 0xd2, 0x79, 0x20, 0x9a, 0xdb, 0xc0, 0xfe, 0x78, 0xcd, 0x5a, 0xf4,
  0x1f, 0xdd, 0xa8, 0x33, 0x88, 0x07, 0xc7, 0x31, 0xb1, 0x12, 0x10, 0x59, 0x27, 0x80, 0xec, 0x5f,
  0x60, 0x51, 0x7f, 0xa9, 0x19, 0xb5, 0x4a, 0x0d, 0x2d, 0xe5, 0x7a, 0x9f, 0x93, 0xc9, 0x9c, 0xef,
  0xa0, 0xe0, 0x3b, 0x4d, 0xae, 0x2a, 0xf5, 0xb0, 0xc8, 0xeb, 0xbb, 0x3c, 0x83, 0x53, 0x99, 0x61,
  0x17, 0x2b, 0x04, 0x7e, 0xba, 0x77, 0xd6, 0x26, 0xe1, 0x69, 0x14, 0x63, 0x55, 0x21, 0x0c, 0x7d]

def invSub (byte : UInt8) : UInt8 := invSboxTable.getD byte.toNat 0

theorem invSub_sub : ∀ byte : UInt8, invSub (sub byte) = byte := by decide +kernel

/-- InvShiftRows and InvSubBytes: byte `r + 4c` of the result is S⁻¹(byte `r + 4(c - r)`). -/
def invSubShift (state : Array UInt8) : Array UInt8 :=
  (List.range 16).toArray.map fun i =>
    let row := i % 4
    let column := i / 4
    invSub state[row + 4 * ((column + 4 - row) % 4)]!

/-- Multiplication by 9, 11, 13 and 14 in GF(2⁸). -/
def mul9 (byte : UInt8) : UInt8 := xtime (xtime (xtime byte)) ^^^ byte
def mul11 (byte : UInt8) : UInt8 := xtime (xtime (xtime byte) ^^^ byte) ^^^ byte
def mul13 (byte : UInt8) : UInt8 := xtime (xtime (xtime byte ^^^ byte)) ^^^ byte
def mul14 (byte : UInt8) : UInt8 := xtime (xtime (xtime byte ^^^ byte) ^^^ byte)

def invMixColumns (state : Array UInt8) : Array UInt8 :=
  (List.range 16).toArray.map fun i =>
    let row := i % 4
    let base := 4 * (i / 4)
    let a (k : Nat) := state[base + (row + k) % 4]!
    mul14 (a 0) ^^^ mul11 (a 1) ^^^ mul13 (a 2) ^^^ mul9 (a 3)

/-- Decrypt one 16-byte block with the round keys of `rounds` rounds. -/
def decryptRounds (keys : ByteArray) (rounds : Nat) (block : ByteArray) : ByteArray :=
  let state := invSubShift (addRoundKey ((List.range 16).toArray.map fun i => block.get! i) keys rounds)
  let state := (List.range' 1 (rounds - 1)).foldr
    (fun round state => invSubShift (invMixColumns (addRoundKey state keys round))) state
  ByteArray.mk (addRoundKey state keys 0)

def decryptBlock (key block : ByteArray) : ByteArray := decryptRounds (expandKey key) 10 block

def decryptBlock256 (key block : ByteArray) : ByteArray := decryptRounds (expandKey256 key) 14 block

/-! ## Proofs -/

theorem xtime_eq : ∀ a : UInt8,
    xtime a = (a <<< 1) ^^^ (if a.toBitVec.getLsbD 7 then 0x1b else 0) := by decide +kernel

/-- Multiplication by x is linear over XOR. -/
theorem xtime_xor (a b : UInt8) : xtime (a ^^^ b) = xtime a ^^^ xtime b := by
  rw [xtime_eq, xtime_eq, xtime_eq]
  have hs : (a ^^^ b) <<< 1 = (a <<< 1) ^^^ (b <<< 1) := by
    apply UInt8.eq_of_toBitVec_eq; simp [BitVec.shiftLeft_xor_distrib]
  rw [hs]
  simp only [UInt8.toBitVec_xor, BitVec.getLsbD_xor]
  cases a.toBitVec.getLsbD 7 <;> cases b.toBitVec.getLsbD 7 <;> simp <;>
    (apply UInt8.eq_of_toBitVec_eq; simp) <;> ac_nf <;>
    simp [← BitVec.xor_assoc, BitVec.xor_self]

theorem mul9_xor (a b : UInt8) : mul9 (a ^^^ b) = mul9 a ^^^ mul9 b := by
  simp only [mul9, xtime_xor]; ac_rfl
theorem mul11_xor (a b : UInt8) : mul11 (a ^^^ b) = mul11 a ^^^ mul11 b := by
  simp only [mul11, xtime_xor]; ac_rfl
theorem mul13_xor (a b : UInt8) : mul13 (a ^^^ b) = mul13 a ^^^ mul13 b := by
  simp only [mul13, xtime_xor]; ac_rfl
theorem mul14_xor (a b : UInt8) : mul14 (a ^^^ b) = mul14 a ^^^ mul14 b := by
  simp only [mul14, xtime_xor]; ac_rfl

/-- MixColumns on one column, row 0, and its rotations. -/
def mixRow (x0 x1 x2 x3 : UInt8) : UInt8 := xtime x0 ^^^ (xtime x1 ^^^ x1) ^^^ x2 ^^^ x3

def invMixRow (x0 x1 x2 x3 : UInt8) : UInt8 := mul14 x0 ^^^ mul11 x1 ^^^ mul13 x2 ^^^ mul9 x3

theorem coefficient0 : ∀ x : UInt8,
    mul14 (xtime x) ^^^ mul11 x ^^^ mul13 x ^^^ (mul9 (xtime x) ^^^ mul9 x) = x := by decide +kernel
theorem coefficient1 : ∀ x : UInt8,
    (mul14 (xtime x) ^^^ mul14 x) ^^^ mul11 (xtime x) ^^^ mul13 x ^^^ mul9 x = 0 := by decide +kernel
theorem coefficient2 : ∀ x : UInt8,
    mul14 x ^^^ (mul11 (xtime x) ^^^ mul11 x) ^^^ mul13 (xtime x) ^^^ mul9 x = 0 := by decide +kernel
theorem coefficient3 : ∀ x : UInt8,
    mul14 x ^^^ mul11 x ^^^ (mul13 (xtime x) ^^^ mul13 x) ^^^ mul9 (xtime x) = 0 := by decide +kernel

/-- InvMixColumns undoes MixColumns on a column. -/
theorem invMixRow_mixRow (x0 x1 x2 x3 : UInt8) :
    invMixRow (mixRow x0 x1 x2 x3) (mixRow x1 x2 x3 x0) (mixRow x2 x3 x0 x1) (mixRow x3 x0 x1 x2) = x0 := by
  have h : invMixRow (mixRow x0 x1 x2 x3) (mixRow x1 x2 x3 x0) (mixRow x2 x3 x0 x1) (mixRow x3 x0 x1 x2) =
      (mul14 (xtime x0) ^^^ mul11 x0 ^^^ mul13 x0 ^^^ (mul9 (xtime x0) ^^^ mul9 x0)) ^^^
      ((mul14 (xtime x1) ^^^ mul14 x1) ^^^ mul11 (xtime x1) ^^^ mul13 x1 ^^^ mul9 x1) ^^^
      (mul14 x2 ^^^ (mul11 (xtime x2) ^^^ mul11 x2) ^^^ mul13 (xtime x2) ^^^ mul9 x2) ^^^
      (mul14 x3 ^^^ mul11 x3 ^^^ (mul13 (xtime x3) ^^^ mul13 x3) ^^^ mul9 (xtime x3)) := by
    simp only [invMixRow, mixRow, mul9_xor, mul11_xor, mul13_xor, mul14_xor]
    ac_rfl
  rw [h, coefficient0, coefficient1, coefficient2, coefficient3]
  simp

theorem lt16_cases (i : Nat) (h : i < 16) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega

theorem invMixColumns_mixColumns (state : Array UInt8) (h : state.size = 16) :
    invMixColumns (mixColumns state) = state := by
  apply Array.ext
  · simp [invMixColumns, h]
  · intro i hi _
    have hi' : i < 16 := by simpa [invMixColumns] using hi
    rcases lt16_cases i hi' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [invMixColumns, mixColumns] <;>
      (rw [← getElem!_pos]; exact invMixRow_mixRow _ _ _ _)

theorem invSubShift_subShift (state : Array UInt8) (h : state.size = 16) :
    invSubShift (subShift state) = state := by
  apply Array.ext
  · simp [invSubShift, h]
  · intro i hi _
    have hi' : i < 16 := by simpa [invSubShift] using hi
    rcases lt16_cases i hi' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [invSubShift, subShift, invSub_sub] <;> (rw [← getElem!_pos])

theorem addRoundKey_addRoundKey (state : Array UInt8) (h : state.size = 16) (keys : ByteArray)
    (round : Nat) : addRoundKey (addRoundKey state keys round) keys round = state := by
  apply Array.ext
  · simp [addRoundKey, h]
  · intro i hi _
    have hi' : i < 16 := by simpa [addRoundKey] using hi
    simp [addRoundKey, hi']
    rw [← getElem!_pos state i (by omega), UInt8.xor_assoc, UInt8.xor_self, UInt8.xor_zero]

theorem addRoundKey_size (state : Array UInt8) (keys : ByteArray) (round : Nat) :
    (addRoundKey state keys round).size = 16 := by simp [addRoundKey]

theorem subShift_size (state : Array UInt8) : (subShift state).size = 16 := by simp [subShift]

theorem mixColumns_size (state : Array UInt8) : (mixColumns state).size = 16 := by simp [mixColumns]

theorem foldr_foldl_inverse (f g : Nat → Array UInt8 → Array UInt8)
    (hf : ∀ round state, (f round state).size = 16)
    (hg : ∀ round state, state.size = 16 → g round (f round state) = state) :
    ∀ (rounds : List Nat) (state : Array UInt8), state.size = 16 →
      rounds.foldr g (rounds.foldl (fun state round => f round state) state) = state := by
  intro rounds
  induction rounds with
  | nil => intro state _; rfl
  | cons round rest ih =>
    intro state h
    simp only [List.foldl_cons, List.foldr_cons]
    rw [ih _ (hf _ _), hg _ _ h]

theorem block_state (data : Array UInt8) (h : data.size = 16) :
    (List.range 16).toArray.map (fun i => (ByteArray.mk data).get! i) = data := by
  apply Array.ext
  · simp [h]
  · intro i hi _
    have hi' : i < 16 := by simpa using hi
    simp [ByteArray.get!]
    rw [← getElem!_pos data i (by omega)]

theorem block_of_state (block : ByteArray) (h : block.size = 16) :
    ByteArray.mk ((List.range 16).toArray.map fun i => block.get! i) = block := by
  cases block with
  | mk data =>
    have : data.size = 16 := h
    rw [block_state data this]

/-- Decrypting an encryption under the same round keys gives the block back, for every
    key schedule and round count. -/
theorem decryptRounds_encryptRounds (keys : ByteArray) (rounds : Nat) (block : ByteArray)
    (h : block.size = 16) : decryptRounds keys rounds (encryptRounds keys rounds block) = block := by
  simp only [encryptRounds, Id.run]
  simp
  simp only [decryptRounds, pure]
  have hstate : ∀ (r : List Nat) (state : Array UInt8), state.size = 16 →
      (r.foldl (fun b a => addRoundKey (mixColumns (subShift b)) keys a) state).size = 16 := by
    intro r
    induction r with
    | nil => intro state h; exact h
    | cons a rest ih => intro state _; exact ih _ (addRoundKey_size _ _ _)
  have h0 := addRoundKey_size (Array.map (fun i => block.get! i) (Array.range 16)) keys 0
  rw [block_state _ (addRoundKey_size _ _ _), addRoundKey_addRoundKey _ (subShift_size _),
    invSubShift_subShift _ (hstate _ _ h0),
    foldr_foldl_inverse (fun round state => addRoundKey (mixColumns (subShift state)) keys round)
      (fun round state => invSubShift (invMixColumns (addRoundKey state keys round)))
      (fun _ _ => addRoundKey_size _ _ _)
      (fun round state hs => by
        rw [addRoundKey_addRoundKey _ (mixColumns_size _), invMixColumns_mixColumns _ (subShift_size _),
          invSubShift_subShift _ hs])
      _ _ h0,
    addRoundKey_addRoundKey _ (by simp)]
  have := block_of_state block h
  simpa using this

theorem decryptBlock_encryptBlock (key block : ByteArray) (h : block.size = 16) :
    decryptBlock key (encryptBlock key block) = block :=
  decryptRounds_encryptRounds _ _ _ h

theorem decryptBlock256_encryptBlock256 (key block : ByteArray) (h : block.size = 16) :
    decryptBlock256 key (encryptBlock256 key block) = block :=
  decryptRounds_encryptRounds _ _ _ h

/-- Remove PKCS#7 padding: the last byte `n`, from 1 to 16, and `n` bytes of value `n`. -/
def pkcs7Unpad (data : ByteArray) : Option ByteArray :=
  let count := (data.get! (data.size - 1)).toNat
  if 0 < count ∧ count ≤ 16 ∧ count ≤ data.size ∧
      (data.extract (data.size - count) data.size).data.all (· == UInt8.ofNat count) then
    some (data.extract 0 (data.size - count))
  else none

/-- Unpadding a padding gives the data back. -/
theorem pkcs7Unpad_pkcs7Pad (data : ByteArray) : pkcs7Unpad (pkcs7Pad data) = some data := by
  have ⟨hsize, _, _⟩ := pkcs7Pad_size data
  generalize hc : 16 - data.size % 16 = count at hsize
  have hc1 : 0 < count := by omega
  have hc16 : count ≤ 16 := by omega
  let pad : ByteArray := ByteArray.mk (Array.replicate count (UInt8.ofNat count))
  have hpad : pkcs7Pad data = data ++ pad := by simp [pkcs7Pad, pad, hc]
  have hpadsize : pad.size = count := by simp [pad, ← ByteArray.size_data]
  have hlast : (pkcs7Pad data).get! ((pkcs7Pad data).size - 1) = UInt8.ofNat count := by
    have hlt : (pkcs7Pad data).size - 1 < (pkcs7Pad data).size := by omega
    simp only [hpad, ByteArray.get!]
    rw [hpad] at hlt
    rw [getElem!_pos _ _ (by simpa [← ByteArray.size_data] using hlt)]
    show (data ++ pad)[(data ++ pad).size - 1] = _
    rw [ByteArray.getElem_append_right (by simp [hpadsize]; omega)]
    simp [pad, ByteArray.getElem_eq_getElem_data]
  have htoNat : (UInt8.ofNat count).toNat = count := by
    simp; omega
  have hright : (pkcs7Pad data).extract ((pkcs7Pad data).size - count) (pkcs7Pad data).size = pad := by
    rw [hpad]; exact ByteArray.extract_append_eq_right (by simp [hpadsize]) (by simp)
  have hleft : (pkcs7Pad data).extract 0 ((pkcs7Pad data).size - count) = data := by
    rw [hpad]; exact ByteArray.extract_append_eq_left (by simp [hpadsize])
  simp only [pkcs7Unpad, hlast, htoNat, hright, hleft]
  have hall : pad.data.all (· == UInt8.ofNat count) = true := by
    rw [Array.all_eq_true]; intro i hi; simp [pad]
  simp [hc1, hc16, hsize]
  exact hall

/-! ## CBC -/

/-- A 16-byte block XORed with the first 16 bytes of \`previous\`. -/
def xorBlock (block previous : ByteArray) : ByteArray :=
  ByteArray.mk ((List.range 16).toArray.map fun i => block.get! i ^^^ previous.get! i)

/-- Block \`index\` of \`data\`: its bytes \`16 * index\` to \`16 * index + 15\`. -/
def blockAt (data : ByteArray) (index : Nat) : ByteArray :=
  ByteArray.mk ((List.range 16).toArray.map fun i => data.get! (16 * index + i))

/-- The whole 16-byte blocks of \`data\`. -/
def blocksOf (data : ByteArray) : List ByteArray := (List.range (data.size / 16)).map (blockAt data)

def joinBlocks : List ByteArray → ByteArray
  | [] => ByteArray.empty
  | block :: rest => block ++ joinBlocks rest

/-- CBC encryption of a list of plaintext blocks under round keys of 14 rounds. -/
def cbcChain (keys : ByteArray) (previous : ByteArray) : List ByteArray → List ByteArray
  | [] => []
  | block :: rest =>
    let cipher := encryptRounds keys 14 (xorBlock block previous)
    cipher :: cbcChain keys cipher rest

def cbcUnchain (keys : ByteArray) (previous : ByteArray) : List ByteArray → List ByteArray
  | [] => []
  | cipher :: rest => xorBlock (decryptRounds keys 14 cipher) previous :: cbcUnchain keys cipher rest

/-- AES-256 CBC decryption over whole 16-byte blocks. -/
def cbcDecrypt256 (key iv data : ByteArray) : ByteArray :=
  joinBlocks (cbcUnchain (expandKey256 key) iv (blocksOf data))

theorem encryptRounds_size (keys : ByteArray) (rounds : Nat) (block : ByteArray) :
    (encryptRounds keys rounds block).size = 16 := by
  simp only [encryptRounds, Id.run]
  exact addRoundKey_size _ _ _

theorem xorBlock_size (block previous : ByteArray) : (xorBlock block previous).size = 16 := by
  simp [xorBlock, ← ByteArray.size_data]

theorem blockAt_size (data : ByteArray) (index : Nat) : (blockAt data index).size = 16 := by
  simp [blockAt, ← ByteArray.size_data]

theorem xorBlock_xorBlock (block previous : ByteArray) (h : block.size = 16) :
    xorBlock (xorBlock block previous) previous = block := by
  cases block with
  | mk data =>
    have hd : data.size = 16 := h
    simp only [xorBlock]
    congr 1
    apply Array.ext
    · simp [hd]
    · intro i hi _
      have hi' : i < 16 := by simpa using hi
      simp [ByteArray.get!, hi', UInt8.xor_assoc]
      rw [← getElem!_pos data i (by omega)]

theorem cbcUnchain_cbcChain (keys previous : ByteArray) (blocks : List ByteArray)
    (h : ∀ block ∈ blocks, block.size = 16) :
    cbcUnchain keys previous (cbcChain keys previous blocks) = blocks := by
  induction blocks generalizing previous with
  | nil => rfl
  | cons block rest ih =>
    simp only [cbcChain, cbcUnchain]
    rw [decryptRounds_encryptRounds _ _ _ (xorBlock_size _ _),
      xorBlock_xorBlock _ _ (h block (by simp)), ih _ (fun b hb => h b (by simp [hb]))]

theorem cbcChain_size (keys previous : ByteArray) (blocks : List ByteArray) :
    ∀ cipher ∈ cbcChain keys previous blocks, cipher.size = 16 := by
  induction blocks generalizing previous with
  | nil => simp [cbcChain]
  | cons block rest ih =>
    intro cipher hc
    simp only [cbcChain, List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact encryptRounds_size _ _ _
    · exact ih _ cipher hc

theorem joinBlocks_size (blocks : List ByteArray) (h : ∀ block ∈ blocks, block.size = 16) :
    (joinBlocks blocks).size = 16 * blocks.length := by
  induction blocks with
  | nil => rfl
  | cons block rest ih =>
    simp only [joinBlocks, ByteArray.size_append, List.length_cons,
      h block (by simp), ih (fun b hb => h b (by simp [hb]))]
    omega

theorem get!_append_left (a b : ByteArray) (i : Nat) (hi : i < a.size) : (a ++ b).get! i = a.get! i := by
  simp only [ByteArray.get!]
  rw [getElem!_pos (a ++ b).data i (by simp [← ByteArray.size_data] at hi ⊢; omega),
    getElem!_pos a.data i (by simpa [← ByteArray.size_data] using hi)]
  show (a ++ b)[i]'(by simp; omega) = a[i]
  exact ByteArray.getElem_append_left hi

theorem get!_append_right (a b : ByteArray) (i : Nat) : (a ++ b).get! (a.size + i) = b.get! i := by
  simp only [ByteArray.get!]
  by_cases hi : i < b.size
  · rw [getElem!_pos (a ++ b).data (a.size + i) (by simp [← ByteArray.size_data] at hi ⊢; omega),
      getElem!_pos b.data i (by simpa [← ByteArray.size_data] using hi)]
    show (a ++ b)[a.size + i]'(by simp; omega) = b[i]
    rw [ByteArray.getElem_append_right (by omega)]
    simp
  · rw [getElem!_neg (a ++ b).data (a.size + i) (by simp [← ByteArray.size_data] at hi ⊢; omega),
      getElem!_neg b.data i (by simpa [← ByteArray.size_data] using hi)]

theorem get!_joinBlocks (blocks : List ByteArray) (h : ∀ block ∈ blocks, block.size = 16)
    (i j : Nat) (hi : i < blocks.length) (hj : j < 16) :
    (joinBlocks blocks).get! (16 * i + j) = blocks[i].get! j := by
  induction blocks generalizing i with
  | nil => simp at hi
  | cons block rest ih =>
    have hb : block.size = 16 := h block (by simp)
    cases i with
    | zero => simp only [joinBlocks]; simp only [Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
              exact get!_append_left _ _ _ (by omega)
    | succ i =>
      simp only [joinBlocks, List.getElem_cons_succ]
      rw [show 16 * (i + 1) + j = block.size + (16 * i + j) by rw [hb]; omega, get!_append_right]
      exact ih (fun b hb' => h b (by simp [hb'])) i (by simpa using hi)

theorem blockAt_get! (data : ByteArray) (index j : Nat) (hj : j < 16) :
    (blockAt data index).get! j = data.get! (16 * index + j) := by
  simp only [blockAt, ByteArray.get!]
  rw [getElem!_pos _ j (by simpa using hj)]
  simp

theorem blockAt_joinBlocks (blocks : List ByteArray) (h : ∀ block ∈ blocks, block.size = 16)
    (i : Nat) (hi : i < blocks.length) : blockAt (joinBlocks blocks) i = blocks[i] := by
  have hsize : blocks[i].size = 16 := h _ (List.getElem_mem hi)
  rw [← block_of_state blocks[i] hsize]
  simp only [blockAt]
  congr 1
  apply Array.ext
  · simp
  · intro j hj _
    have hj' : j < 16 := by simpa using hj
    simp only [List.getElem_toArray, Array.getElem_map, List.getElem_range]
    exact get!_joinBlocks blocks h i j hi hj'

theorem blocksOf_joinBlocks (blocks : List ByteArray) (h : ∀ block ∈ blocks, block.size = 16) :
    blocksOf (joinBlocks blocks) = blocks := by
  apply List.ext_getElem
  · simp [blocksOf, joinBlocks_size blocks h]
  · intro i h1 h2
    simp only [blocksOf, List.getElem_map, List.getElem_range]
    exact blockAt_joinBlocks blocks h i h2

theorem joinBlocks_blocksOf (data : ByteArray) (h : data.size % 16 = 0) :
    joinBlocks (blocksOf data) = data := by
  have hsizes : ∀ block ∈ blocksOf data, block.size = 16 := by
    intro block hb
    simp only [blocksOf, List.mem_map] at hb
    obtain ⟨_, _, rfl⟩ := hb
    exact blockAt_size _ _
  have hlen : (blocksOf data).length = data.size / 16 := by simp [blocksOf]
  have hsize : (joinBlocks (blocksOf data)).size = data.size := by
    rw [joinBlocks_size _ hsizes, hlen]; omega
  apply ByteArray.ext
  apply Array.ext
  · simpa [← ByteArray.size_data] using hsize
  · intro k hk1 hk2
    have hk : k < data.size := by simpa [← ByteArray.size_data] using hk2
    have hget : (joinBlocks (blocksOf data)).get! k = data.get! k := by
      have hq : k / 16 < (blocksOf data).length := by rw [hlen]; omega
      have := get!_joinBlocks (blocksOf data) hsizes (k / 16) (k % 16) hq (by omega)
      rw [show 16 * (k / 16) + k % 16 = k by omega] at this
      rw [this]
      simp only [blocksOf, List.getElem_map, List.getElem_range]
      rw [blockAt_get! _ _ _ (by omega), show 16 * (k / 16) + k % 16 = k by omega]
    simp only [ByteArray.get!] at hget
    rw [getElem!_pos _ k hk1, getElem!_pos _ k hk2] at hget
    exact hget

theorem xorBlock_blockAt (data previous : ByteArray) (index : Nat) :
    xorBlock (blockAt data index) previous =
      ByteArray.mk (Array.map (fun i => data.get! (16 * index + i) ^^^ previous.get! i) (Array.range 16)) := by
  simp only [xorBlock]
  congr 1
  apply Array.ext
  · simp
  · intro j hj _
    have hj' : j < 16 := by simpa using hj
    simp only [List.getElem_toArray, Array.getElem_map, List.getElem_range, Array.getElem_range]
    rw [blockAt_get! _ _ _ hj']

theorem cbcEncrypt256_eq (key iv data : ByteArray) :
    cbcEncrypt256 key iv data = joinBlocks (cbcChain (expandKey256 key) iv (blocksOf data)) := by
  have step : ∀ (indices : List Nat) (previous out : ByteArray),
      (indices.foldl (fun b a =>
        (encryptRounds (expandKey256 key) 14
            (ByteArray.mk (Array.map (fun i => data.get! (16 * a + i) ^^^ b.fst.get! i) (Array.range 16))),
          b.snd ++ encryptRounds (expandKey256 key) 14
            (ByteArray.mk (Array.map (fun i => data.get! (16 * a + i) ^^^ b.fst.get! i) (Array.range 16)))))
        (previous, out)).snd =
      out ++ joinBlocks (cbcChain (expandKey256 key) previous (indices.map (blockAt data))) := by
    intro indices
    induction indices with
    | nil => intro previous out; simp [cbcChain, joinBlocks]
    | cons index rest ih =>
      intro previous out
      simp only [List.foldl_cons, List.map_cons, cbcChain, joinBlocks]
      rw [ih, xorBlock_blockAt, ByteArray.append_assoc]
  simp only [cbcEncrypt256, Id.run]
  simp
  rw [step]
  simp [blocksOf, List.range_eq_range', pure]

/-- CBC decryption undoes CBC encryption for data of whole 16-byte blocks, under any key
    and IV. -/
theorem cbcDecrypt256_cbcEncrypt256 (key iv data : ByteArray) (h : data.size % 16 = 0) :
    cbcDecrypt256 key iv (cbcEncrypt256 key iv data) = data := by
  have hsizes : ∀ block ∈ blocksOf data, block.size = 16 := by
    intro block hb
    simp only [blocksOf, List.mem_map] at hb
    obtain ⟨_, _, rfl⟩ := hb
    exact blockAt_size _ _
  rw [cbcEncrypt256_eq, cbcDecrypt256, blocksOf_joinBlocks _ (cbcChain_size _ _ _),
    cbcUnchain_cbcChain _ _ _ hsizes, joinBlocks_blocksOf _ h]

/-- The legitimation's encryption is invertible: decrypting and unpadding gives the
    plaintext back (`TlsLegitimation` pads with `pkcs7Pad` and encrypts with
    `cbcEncrypt256`). -/
theorem pkcs7Unpad_cbcDecrypt256 (key iv data : ByteArray) :
    pkcs7Unpad (cbcDecrypt256 key iv (cbcEncrypt256 key iv (pkcs7Pad data))) = some data := by
  rw [cbcDecrypt256_cbcEncrypt256 _ _ _ (pkcs7Pad_size data).2.1, pkcs7Unpad_pkcs7Pad]

end Aes

end LeanS7CommPlus
