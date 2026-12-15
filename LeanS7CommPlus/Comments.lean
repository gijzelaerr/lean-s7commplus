import LeanS7CommPlus.Inflate
import LeanS7CommPlus.Xml

/-!
# Preset-dictionary streams and comment documents

An EXPLORE attribute that carries a document holds one or more zlib streams compressed
against a Siemens preset dictionary; an S7-1500 puts a version before each and a checksum
after it, so s7commplus searches the bytes for zlib headers (`iter_preset_headers`,
`iter_preset_streams` in s7commplus/blob_decompressor.py). `presetHeaders` and
`presetStreams` do the same. The dictionaries themselves are LGPL-3.0 and are passed in;
only their identities (Adler-32, kind, version), which are the file names of
s7commplus/zlib_dicts/, are listed here.

`lineComments` reads the `<Comment>` entries of `LineComm` and `TagLineComm` documents as
s7commplus `_parse_comments` (s7commplus/comments.py) does.
-/

namespace LeanS7CommPlus.Comments

open LeanS7CommPlus.Inflate (presetHeader inflate adler32 InflateResult)

/-- A preset dictionary: its Adler-32, its kind and its version. -/
structure PresetIdentity where
  adler : UInt32
  kind : String
  version : UInt32
  deriving BEq, Repr

/-- The dictionaries s7commplus knows, from its file names `{adler}_{kind}_{version}.xml`
    (s7commplus/zlib_dicts/, extracted from thomas-v2/S7CommPlusDriver). -/
def presetIdentities : List PresetIdentity := [
  ⟨0x1398a37f, "CompilerSettings", 0x90000001⟩,
  ⟨0x1bac39f0, "DebugInfo", 0x90000001⟩,
  ⟨0x3c55436a, "LineComm", 0x98000001⟩,
  ⟨0x4b8416f0, "IntfDesc", 0x90000001⟩,
  ⟨0x5814b03b, "IdentES", 0x98000001⟩,
  ⟨0x66052b13, "DebugInfo IntfDesc", 0x98000001⟩,
  ⟨0x79b2bda3, "LineComm", 0x90000001⟩,
  ⟨0x81d8db20, "IdentES", 0x90000002⟩,
  ⟨0x845fc605, "NWT", 0x98000001⟩,
  ⟨0x9b6a3a92, "ExtRefData", 0x90000001⟩,
  ⟨0xab6fa31e, "NWC", 0x90000001⟩,
  ⟨0xb0155ff8, "IntRefData", 0x98000001⟩,
  ⟨0xc5d26ac3, "NWC", 0x98000001⟩,
  ⟨0xce9b821b, "IntfDescTag", 0x90000001⟩,
  ⟨0xda4a88f4, "IntRefData", 0x90000001⟩,
  ⟨0xdf91b6bb, "IdentES", 0x90000001⟩,
  ⟨0xe2729ea1, "TagLineComm", 0x90000001⟩,
  ⟨0xefaeae49, "BodyDesc", 0x90000001⟩,
  ⟨0xfd69ac74, "NWT", 0x90000001⟩]

theorem presetIdentities_adler_unique :
    (presetIdentities.map (·.adler)).Nodup := by decide

/-- The offset and dictionary of every preset-dictionary zlib header in `data` whose
    dictionary is known, in order (`iter_preset_headers`). -/
def presetHeaders (data : ByteArray) : List (Nat × PresetIdentity) :=
  (List.range data.size).filterMap fun offset => do
    let adler ← presetHeader data offset
    let preset ← presetIdentities.find? (·.adler == adler)
    pure (offset, preset)

theorem presetHeaders_header (data : ByteArray) (offset : Nat) (p : PresetIdentity)
    (h : (offset, p) ∈ presetHeaders data) :
    presetHeader data offset = some p.adler ∧ p ∈ presetIdentities := by
  simp only [presetHeaders, List.mem_filterMap, List.mem_range] at h
  obtain ⟨o, _, hs⟩ := h
  cases hh : presetHeader data o with
  | none => simp [hh, bind, Option.bind] at hs
  | some a =>
    cases hf : presetIdentities.find? (·.adler == a) with
    | none => simp [hh, hf, bind, Option.bind] at hs
    | some q =>
      simp [hh, hf, bind, Option.bind, pure] at hs
      obtain ⟨rfl, rfl⟩ := hs
      have := List.find?_some hf
      exact ⟨by simpa [eq_comm] using hh.trans (by simp_all), List.mem_of_find?_eq_some hf⟩

/-- A decompressed document and the dictionary it was compressed against. -/
structure PresetStream where
  preset : PresetIdentity
  text : String

/-- Every stream of `data` that inflates with one of `dictionaries` to a non-empty UTF-8
    document (`iter_preset_streams`). A stream whose input ends before its final block is
    skipped here; `decompressobj` gives the part it decoded. -/
def presetStreams (dictionaries : List ByteArray) (data : ByteArray) : List PresetStream :=
  (presetHeaders data).filterMap fun (offset, preset) => do
    let dictionary ← dictionaries.find? (adler32 · == preset.adler)
    match inflate dictionary (data.extract (offset + 6) data.size) with
    | .done output _ =>
      let text ← String.fromUTF8? output
      if text.isEmpty then none else pure { preset, text }
    | _ => none

/-- Python `dict.update`: keys already present keep their place and take the new value,
    new keys are added at the end. -/
def update {κ α : Type} [BEq κ] (d : List (κ × α)) (pairs : List (κ × α)) : List (κ × α) :=
  pairs.foldl (fun acc (k, v) =>
    if acc.any (·.1 == k) then acc.map (fun (k', v') => if k' == k then (k', v) else (k', v'))
    else acc ++ [(k, v)]) d

theorem update_keys_nodup {κ α : Type} [BEq κ] [LawfulBEq κ] (d pairs : List (κ × α))
    (h : (d.map (·.1)).Nodup) : ((update d pairs).map (·.1)).Nodup := by
  unfold update
  induction pairs generalizing d with
  | nil => simpa using h
  | cons p ps ih =>
    obtain ⟨k, v⟩ := p
    simp only [List.foldl_cons]
    apply ih
    split
    · have : (d.map (fun (k', v') => if k' == k then (k', v) else (k', v'))).map (·.1) = d.map (·.1) := by
        simp only [List.map_map]; congr 1; funext x; simp only [Function.comp_apply]; split <;> rfl
      simpa [this] using h
    · rename_i hn
      simp only [List.map_append, List.map_cons, List.map_nil]
      refine List.nodup_append.mpr ⟨h, by simp, ?_⟩
      simp only [List.mem_singleton]
      intro a ha b hb; subst hb; intro hab; subst hab
      apply hn; simp only [List.any_eq_true]
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      exact ⟨x, hx, by simp⟩

/-- Comments by `key` (`Path` in `LineComm`, `RefID` in `TagLineComm`), each with its texts
    by language, read from the `<Comment>` elements of `documents` in order: an entry
    without `key` is skipped, a `<DictEntry>` without text is skipped, its `Language`
    defaults to the empty string, and a comment with no texts adds nothing. -/
def lineComments (documents : List Xml.Element) (key : String) :
    List (String × List (String × String)) :=
  documents.foldl (fun comments document =>
    (document.descendants.filter (·.tag == "Comment")).foldl (fun comments comment =>
      match comment.attr key with
      | none => comments
      | some value =>
        let texts := update [] ((comment.descendants.filter (·.tag == "DictEntry")).filterMap
          fun entry => entry.text.map ((entry.attr "Language").getD "", ·))
        if texts.isEmpty then comments
        else if comments.any (·.1 == value) then
          comments.map fun (k, t) => if k == value then (k, update t texts) else (k, t)
        else comments ++ [(value, texts)]) comments) []

/-- The documents of `streams` of dictionary kind `kind`. -/
def documentsOf (streams : List PresetStream) (kind : String) : Except String (List Xml.Element) :=
  (streams.filter (·.preset.kind == kind)).mapM fun s =>
    match Xml.document s.text with
    | .ok e => .ok e
    | .error m => .error s!"{kind} document is not well-formed XML: {m}"

end LeanS7CommPlus.Comments
