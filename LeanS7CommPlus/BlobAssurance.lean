import LeanS7CommPlus.Blob
import LeanS7CommPlus.AesInverse

/-!
# The layout of the SessionKey blob

Structural theorems for `buildRealPlcBlob`: whenever it returns a blob, the blob is 180
bytes; its first 48 bytes are `blobMetadata`, whose magic, length field and key ids read
back from the bytes (and the length field is the blob's real size); the seed's blinding
bytes sit at 88..108 and the IV at 108..124; and the session key is
`deriveSessionKey key2 challenge`. The arithmetic inside (the curve ladder, the PRESENT
key derivation, the checksum) stays a known-answer boundary, checked by the vectors in
`Tests.lean`.
-/

namespace LeanS7CommPlus
open LeanS7

/-- `natLe` lists the little-endian base-256 digits. -/
theorem natLe_toList (count value : Nat) :
    (natLe count value).toList = (List.range count).map fun i => UInt8.ofNat (value / 256 ^ i % 256) := by
  rw [natLe, byteArray_toList_data]; exact List.toList_data_toByteArray

theorem natLe_size (count value : Nat) : (natLe count value).size = count := by
  simp [natLe]

private theorem foldr_digits (count value : Nat) :
    ((List.range count).map fun i => UInt8.ofNat (value / 256 ^ i % 256)).foldr
      (fun byte acc => acc * 256 + byte.toNat) 0 = value % 256 ^ count := by
  induction count generalizing value with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.foldr_cons]
    have hfun : ((fun i => UInt8.ofNat (value / 256 ^ i % 256)) ∘ Nat.succ) =
        fun i => UInt8.ofNat (value / 256 / 256 ^ i % 256) := by
      funext i; simp [Function.comp, Nat.pow_succ, Nat.div_div_eq_div_mul, Nat.mul_comm]
    rw [hfun, ih]
    simp only [Nat.pow_zero, Nat.div_one]
    have h8 : (UInt8.ofNat (value % 256)).toNat = value % 256 := by
      simp [UInt8.toNat_ofNat']
    rw [h8, Nat.pow_succ', Nat.mod_mul]
    omega

/-- Reading `count` little-endian bytes back gives the value modulo `256 ^ count`. -/
theorem leNat_natLe (count value : Nat) : leNat (natLe count value) = value % 256 ^ count := by
  rw [leNat, natLe_toList]; exact foldr_digits count value


theorem xorBytes_size (a b : ByteArray) : (xorBytes a b).size = min a.size b.size := by
  simp [xorBytes, byteArray_toList_data]

theorem encryptBlock_size (key block : ByteArray) :
    (Aes.encryptBlock key block).size = 16 := Aes.encryptRounds_size _ _ _

/-- With a 24-byte key2: 48 bytes of IV, challenge block and one key2 block, then the
    8 leftover key2 bytes and the 16-byte encrypted checksum. -/
theorem encryptChallengeAndKey2_shape (challengeKey checksumKey : ByteArray) (hashKey : Nat)
    (iv challenge key2 : ByteArray) (hiv : 16 ≤ iv.size) (hch : 18 ≤ challenge.size) (hk : key2.size = 24) :
    let r := encryptChallengeAndKey2 challengeKey checksumKey hashKey iv challenge key2
    r.1.size = 48 ∧ r.1.extract 0 16 = iv.extract 0 16 ∧ r.2.size = 24 := by
  simp [encryptChallengeAndKey2, Id.run, hk]
  simp only [pure, xorBytes_size, encryptBlock_size, ByteArray.size_append, ByteArray.size_extract]
  refine ⟨by omega, ?_, by omega⟩
  rw [ByteArray.append_assoc, ByteArray.extract_append_eq_left (by simp; omega)]

theorem extract_append_of_le {a b : ByteArray} {i j : Nat} (h : j ≤ a.size) :
    (a ++ b).extract i j = a.extract i j := by
  rw [ByteArray.extract_append]
  have : j - a.size = 0 := by omega
  rw [this]; ext1; simp

theorem extract_append_of_ge {a b : ByteArray} {i j : Nat} (h : a.size ≤ i) :
    (a ++ b).extract i j = b.extract (i - a.size) (j - a.size) := by
  rw [ByteArray.extract_append]
  ext1; simp; omega

/-- The seed field is 60 bytes and ends with the 20 blinding bytes. -/
theorem Seed.write_shape {publicKey blinding prng2 seed : ByteArray} {preSeed : Nat}
    (h : Seed.write publicKey preSeed blinding prng2 = some seed) (hb : 20 ≤ blinding.size) :
    seed.size = 60 ∧ seed.extract 40 60 = blinding.extract 0 20 := by
  simp only [Seed.write] at h
  split at h
  · exact absurd h (by simp)
  · obtain rfl := (Option.some.inj h).symm
    constructor
    · simp [natLe_size]; omega
    · rw [extract_append_of_ge (by simp [natLe_size])]
      simp [natLe_size]
      rw [ByteArray.extract_extract]; simp

theorem blobMetadata_size (family : KeyFamily) (publicKey key2 : ByteArray) :
    (blobMetadata family publicKey key2).size = 48 := by
  simp [blobMetadata, natLe_size]

/-- The magic, the length 180 and the two key ids read back from the metadata. -/
theorem blobMetadata_header (family : KeyFamily) (publicKey key2 : ByteArray) :
    leNat ((blobMetadata family publicKey key2).extract 0 4) = 0xfee1dead ∧
    leNat ((blobMetadata family publicKey key2).extract 4 8) = 180 ∧
    leNat ((blobMetadata family publicKey key2).extract 16 24) = (keyId key2).toNat ∧
    leNat ((blobMetadata family publicKey key2).extract 32 40) = (keyId publicKey).toNat := by
  simp only [blobMetadata, ByteArray.append_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ByteArray.extract_append_eq_left (by simp [natLe_size]), leNat_natLe]
  · rw [extract_append_of_ge (by simp [natLe_size]), natLe_size,
      ByteArray.extract_append_eq_left (by simp [natLe_size]), leNat_natLe]
  · rw [extract_append_of_ge (by simp [natLe_size]), natLe_size, extract_append_of_ge (by simp [natLe_size]),
      natLe_size, extract_append_of_ge (by simp [natLe_size]), natLe_size, extract_append_of_ge (by simp [natLe_size]),
      natLe_size]
    simp only [Nat.reduceSub]
    rw [ByteArray.extract_append_eq_left (by simp [natLe_size]), leNat_natLe]
    exact Nat.mod_eq_of_lt (UInt64.toNat_lt _)
  · iterate 7 (rw [extract_append_of_ge (by simp [natLe_size]), natLe_size]; simp only [Nat.reduceSub])
    rw [ByteArray.extract_append_eq_left (by simp [natLe_size]), leNat_natLe]
    exact Nat.mod_eq_of_lt (UInt64.toNat_lt _)

/-- Where every part of the blob sits. -/
theorem buildRealPlcBlob_layout {family : KeyFamily}
    {publicKey challenge key1 key2 iv blinding prng2 blob sessionKey : ByteArray}
    (h : buildRealPlcBlob family publicKey challenge key1 key2 iv blinding prng2 = some (blob, sessionKey))
    (hiv : 16 ≤ iv.size) (hch : 18 ≤ challenge.size) (hk : 24 ≤ key2.size) (hb : 20 ≤ blinding.size) :
    blob.size = 180 ∧
    blob.extract 0 48 = blobMetadata family publicKey key2 ∧
    blob.extract 88 108 = blinding.extract 0 20 ∧
    blob.extract 108 124 = iv.extract 0 16 ∧
    sessionKey = deriveSessionKey key2 challenge := by
  simp only [buildRealPlcBlob] at h
  cases hs : Seed.write publicKey (Seed.preSeed key1) blinding prng2 with
  | none => simp [hs] at h
  | some seed =>
    simp only [hs] at h
    obtain ⟨hseed, hblind⟩ := Seed.write_shape hs hb
    have hk2 : (key2.extract 0 24).size = 24 := by simp; omega
    obtain ⟨hfull, hiv16, hfinal⟩ := encryptChallengeAndKey2_shape
      (Seed.deriveKeys (Seed.preSeed key1)).1 (Seed.deriveKeys (Seed.preSeed key1)).2.1
      (Seed.deriveKeys (Seed.preSeed key1)).2.2 iv challenge (key2.extract 0 24) hiv hch hk2
    simp only [Option.bind_eq_bind, Option.pure_def] at h
    obtain ⟨rfl, rfl⟩ := h
    generalize encryptChallengeAndKey2 _ _ _ iv challenge (key2.extract 0 24) = r at hfull hiv16 hfinal ⊢
    have hm := blobMetadata_size family publicKey key2
    simp only [ByteArray.append_assoc]
    refine ⟨?_, ?_, ?_, ?_, trivial⟩
    · simp only [ByteArray.size_append]; omega
    · exact ByteArray.extract_append_eq_left hm.symm
    · rw [extract_append_of_ge (by omega), hm, extract_append_of_le (by omega)]; exact hblind
    · rw [extract_append_of_ge (by omega), hm, extract_append_of_ge (by omega), hseed,
        extract_append_of_le (by omega)]; exact hiv16

/-- The blob's magic and its length field read back from the bytes, and the length
    field states the blob's real size. -/
theorem buildRealPlcBlob_header {family : KeyFamily}
    {publicKey challenge key1 key2 iv blinding prng2 blob sessionKey : ByteArray}
    (h : buildRealPlcBlob family publicKey challenge key1 key2 iv blinding prng2 = some (blob, sessionKey))
    (hiv : 16 ≤ iv.size) (hch : 18 ≤ challenge.size) (hk : 24 ≤ key2.size) (hb : 20 ≤ blinding.size) :
    leNat (blob.extract 0 4) = 0xfee1dead ∧ leNat (blob.extract 4 8) = blob.size ∧
    leNat (blob.extract 16 24) = (keyId key2).toNat ∧
    leNat (blob.extract 32 40) = (keyId publicKey).toNat := by
  obtain ⟨hsize, hmeta, -, -, -⟩ := buildRealPlcBlob_layout h hiv hch hk hb
  have sub (i j : Nat) (hj : j ≤ 48) : blob.extract i j = (blobMetadata family publicKey key2).extract i j := by
    rw [← hmeta, ByteArray.extract_extract]; congr 1 <;> omega
  obtain ⟨h1, h2, h3, h4⟩ := blobMetadata_header family publicKey key2
  rw [sub 0 4 (by omega), sub 4 8 (by omega), sub 16 24 (by omega), sub 32 40 (by omega), hsize]
  exact ⟨h1, h2, h3, h4⟩
end LeanS7CommPlus
