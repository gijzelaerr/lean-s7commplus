import LeanS7CommPlus.Inflate

/-!
# The XML document of an EXPLORE reply

s7commplus `explore_xml()` EXPLOREs an object and returns the first zlib stream of the
reply it can decompress (`find_and_decompress` in s7commplus/blob_decompressor.py). It looks
for five two-byte magics, in this order, each only at its first occurrence:

- `78 7D`: a stream with a preset dictionary (FDICT set), the dictionary named by the
  Adler-32 in the next four bytes; the raw DEFLATE stream after those six bytes is inflated
  with it, and nothing after the final block (the trailer included) is read;
- `78 01`, `78 5E`, `78 9C`, `78 DA`: a standard zlib stream, inflated and checked against
  the Adler-32 of its output in the four bytes after the final block.

A stream that fails (an unknown dictionary, invalid DEFLATE data, a wrong or missing
Adler-32, output that is not UTF-8) passes to the next magic; with none left there is no
document. One case differs: Python's `zlib.decompressobj` returns what it inflated so far
from a preset-dictionary stream cut short, without an error. That prefix depends on how far
zlib got and is not a document, so `findAndDecompress` refuses such a reply.

The preset dictionaries (LGPL-3.0) are passed in at run time, never compiled in.
-/

namespace LeanS7CommPlus.ExploreXml

open Inflate

/-- The magics `find_and_decompress` looks for, in its order. -/
def magics : List (UInt8 × UInt8) := [(0x78, 0x7d), (0x78, 0x01), (0x78, 0x5e), (0x78, 0x9c), (0x78, 0xda)]

/-- The first offset of two bytes in `data` (Python `bytes.find`). -/
def find (data : ByteArray) (magic : UInt8 × UInt8) : Option Nat :=
  (List.range (data.size - 1)).find? fun i => data.get! i == magic.1 && data.get! (i + 1) == magic.2

/-- Four bytes big-endian. -/
def be32 (data : ByteArray) (offset : Nat) : UInt32 :=
  UInt32.ofNat ((data.get! offset).toNat <<< 24 ||| (data.get! (offset + 1)).toNat <<< 16 |||
    (data.get! (offset + 2)).toNat <<< 8 ||| (data.get! (offset + 3)).toNat)

/-- What decompressing at one offset gives. -/
inductive Attempt where
  /-- A document. -/
  | text (text : String)
  /-- No document here: try the next magic. -/
  | next
  /-- A preset-dictionary stream cut short: the reply is refused. -/
  | refuse
  deriving BEq, Repr

/-- s7commplus `decompress_blob` at a magic's offset, the CMF byte `0x78` there. -/
def attempt (dictionaries : List ByteArray) (data : ByteArray) (offset : Nat) : Attempt :=
  let stream := data.extract offset data.size
  if stream.size ≥ 6 && stream.get! 1 &&& 0x20 != 0 then
    match dictionaries.find? (adler32 · == be32 stream 2) with
    | none => .next
    | some dictionary =>
      match inflate dictionary (stream.extract 6 stream.size) with
      | .done output _ => match String.fromUTF8? output with
        | some text => .text text
        | none => .next
      | .truncated => .refuse
      | .invalid _ => .next
  else if stream.get! 1 &&& 0x20 != 0 then .next
  else
    match inflate ByteArray.empty (stream.extract 2 stream.size) with
    | .done output consumed =>
      if 2 + consumed + 4 ≤ stream.size && be32 stream (2 + consumed) == adler32 output then
        match String.fromUTF8? output with
        | some text => .text text
        | none => .next
      else .next
    | _ => .next

/-- s7commplus `find_and_decompress`: the first document, `none` when no magic gives one,
    or an error for a preset-dictionary stream cut short. -/
def findAndDecompress (dictionaries : List ByteArray) (data : ByteArray) : Except String (Option String) :=
  go magics
where
  go : List (UInt8 × UInt8) → Except String (Option String)
    | [] => .ok none
    | magic :: rest =>
      match find data magic with
      | none => go rest
      | some offset =>
        match attempt dictionaries data offset with
        | .text text => .ok (some text)
        | .next => go rest
        | .refuse => .error s!"the preset-dictionary stream at offset {offset} is cut short"

/-! ## Properties -/

/-- Without any magic in the reply there is no document. -/
theorem findAndDecompress_noMagic (dictionaries : List ByteArray) (data : ByteArray)
    (h : ∀ magic ∈ magics, find data magic = none) : findAndDecompress dictionaries data = .ok none := by
  unfold findAndDecompress
  suffices ∀ ms, (∀ m ∈ ms, find data m = none) → findAndDecompress.go dictionaries data ms = .ok none from
    this magics h
  intro ms hms
  induction ms with
  | nil => rfl
  | cons m rest ih =>
    simp only [findAndDecompress.go, hms m (List.mem_cons_self ..)]
    exact ih fun m' hm' => hms m' (List.mem_cons_of_mem _ hm')

/-- A preset-dictionary header naming no dictionary passed in gives no document there. -/
theorem attempt_unknownDictionary (dictionaries : List ByteArray) (data : ByteArray) (offset : Nat)
    (hsize : (data.extract offset data.size).size ≥ 6)
    (hflag : (data.extract offset data.size).get! 1 &&& 0x20 != 0)
    (hnone : dictionaries.find? (adler32 · == be32 (data.extract offset data.size) 2) = none) :
    attempt dictionaries data offset = .next := by
  simp only [attempt, hsize, hflag, hnone, decide_true, Bool.and_self, ↓reduceIte]

/-- The first magic that gives a document decides: a document found at the preset
    magic is the answer whatever follows. -/
theorem findAndDecompress_preset (dictionaries : List ByteArray) (data : ByteArray) (offset : Nat)
    (text : String) (hfind : find data (0x78, 0x7d) = some offset)
    (hattempt : attempt dictionaries data offset = .text text) :
    findAndDecompress dictionaries data = .ok (some text) := by
  simp [findAndDecompress, magics, findAndDecompress.go, hfind, hattempt]

/-- A standard zlib stream of one stored block, `hi`, with its Adler-32. -/
theorem findAndDecompress_stored :
    (findAndDecompress [] (ByteArray.mk #[0x00, 0x78, 0x01, 0x01, 0x02, 0x00, 0xfd, 0xff, 0x68, 0x69,
      0x01, 0x3b, 0x00, 0xd2])).toOption = some (some "hi") := by
  decide +kernel

/-- `zlib.compress(b"<a/>", 1)`: a fixed-Huffman block whose end-of-block code ends in the
    last byte, with the Adler-32 right after it. -/
theorem findAndDecompress_fixed :
    (findAndDecompress [] (ByteArray.mk #[0x78, 0x01, 0xb3, 0x49, 0xd4, 0xb7, 0x03, 0x00,
      0x02, 0xb3, 0x01, 0x0b])).toOption = some (some "<a/>") := by
  decide +kernel

end LeanS7CommPlus.ExploreXml
