import LeanS7CommPlus.CommentResolution
import LeanS7CommPlus.Tree

/-!
# Comments of the program, from its EXPLORE reply

s7commplus `get_comments()` explores the program once with the attributes
`ObjectVariableTypeName` (233), `InterfaceDescription` (2544) and `LineComments` (2546),
and `CommentCollector.add` walks the objects of the reply breadth first: every data block,
FB and UDT with a name, and every process area, keeps the preset-dictionary documents of
those attributes (s7commplus/comments.py). `collect` does the same over the items of the
reply and resolves the comments with `Comments.resolve`.

Two layers are lenient in s7commplus and strict here. `parse_object` skips a byte it does
not know and `decode_pvalue_to_bytes` reads an attribute of any datatype; this module reads
the items `decodeTrees` accepts, so a reply that only s7commplus reads gives no comments here.
The preset dictionaries are LGPL-3.0 and are passed in at run time (`Comments.presetStreams`).
-/

namespace LeanS7CommPlus.Comments

/-- An object of an EXPLORE reply: its relation and class ids, its attributes as the bytes
    `decode_pvalue_to_bytes` gives (`Value.rawBytes`; a later attribute with the same id
    replaces an earlier one) and the objects inside it. -/
structure ExploredObject where
  relationId : UInt32
  classId : UInt32
  attributes : List (UInt32 × ByteArray)
  children : List ExploredObject

/-- An object still open while the items are read: its children in reverse order. -/
structure OpenObject where
  relationId : UInt32
  classId : UInt32
  attributes : List (UInt32 × ByteArray)
  children : List ExploredObject

def setAttribute (attributes : List (UInt32 × ByteArray)) (id : UInt32) (value : ByteArray) :
    List (UInt32 × ByteArray) :=
  if attributes.any (·.1 == id) then attributes.map fun (k, v) => if k == id then (k, value) else (k, v)
  else attributes ++ [(id, value)]

def OpenObject.close (o : OpenObject) : ExploredObject :=
  { relationId := o.relationId, classId := o.classId, attributes := o.attributes,
    children := o.children.reverse }

/-- One item: an object start opens an object, an object end closes it into its parent (or
    the top-level list, kept in reverse), an attribute is set on the innermost object. Struct
    attributes, relations and the variable lists carry nothing `add` reads. -/
def readItem (state : List OpenObject × List ExploredObject) : Item → List OpenObject × List ExploredObject
  | .objectStart relationId classId .. =>
    ({ relationId, classId, attributes := [], children := [] } :: state.1, state.2)
  | .objectEnd =>
    match state.1 with
    | o :: parent :: rest => ({ parent with children := o.close :: parent.children } :: rest, state.2)
    | [o] => ([], o.close :: state.2)
    | [] => state
  | .attribute id value =>
    match state.1 with
    | o :: rest => ({ o with attributes := setAttribute o.attributes id value.rawBytes } :: rest, state.2)
    | [] => state
  | _ => state

/-- The top-level objects of the items of `decodeTrees`, in order. -/
def objectsOf (items : List Item) : List ExploredObject :=
  (items.foldl readItem ([], [])).2.reverse

/-- The objects level by level, as `add` takes them from its queue: each object, then
    (after the rest of its level) its children. `fuel` bounds the depth. -/
def breadthFirst : Nat → List ExploredObject → List ExploredObject
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, level => level ++ breadthFirst fuel (level.flatMap (·.children))

/-- The big-endian 16-bit units of `bytes`, and whether a byte is left over. -/
def units16 : List UInt8 → List Nat × Bool
  | [] => ([], false)
  | [_] => ([], true)
  | h :: l :: rest => let (us, odd) := units16 rest; ((h.toNat * 256 + l.toNat) :: us, odd)

def isHigh (u : Nat) : Bool := 0xD800 ≤ u && u < 0xDC00
def isLow (u : Nat) : Bool := 0xDC00 ≤ u && u < 0xE000

/-- UTF-16 units as Python's decoder with `errors="replace"` reads them: a lone surrogate is
    U+FFFD, and so is a byte left over, together with a high surrogate just before it. -/
def utf16Units (odd : Bool) : List Nat → List Char
  | [] => if odd then ['\uFFFD'] else []
  | [u] => if isHigh u then ['\uFFFD']
    else (if isLow u then '\uFFFD' else Char.ofNat u) :: (if odd then ['\uFFFD'] else [])
  | u :: v :: rest =>
    if isHigh u && isLow v then Char.ofNat (0x10000 + (u - 0xD800) * 0x400 + (v - 0xDC00)) :: utf16Units odd rest
    else (if isHigh u || isLow u then '\uFFFD' else Char.ofNat u) :: utf16Units odd (v :: rest)
termination_by units => units.length

/-- Python's `bytes.decode("utf-16-be", errors="replace")`. -/
def utf16be (bytes : List UInt8) : List Char :=
  let (us, odd) := units16 bytes
  utf16Units odd us

/-- A block's name as `add` reads it (s7commplus `decode_object_name`): UTF-16BE when it has a
    zero byte, else UTF-8, or one character per byte when it is not valid UTF-8; without
    trailing NULs. -/
def objectName (raw : ByteArray) : String :=
  let bytes := raw.toList
  let chars := if bytes.contains 0 then utf16be bytes
    else match String.fromUTF8? raw with
      | some text => text.toList
      | none => bytes.map fun b => Char.ofNat b.toNat
  String.ofList (chars.reverse.dropWhile (· == '\x00')).reverse

/-- `ATTRIBUTES`: the name, the interface and the comments. -/
def attributes : List UInt32 := [233, 2544, 2546]

/-- The process areas by relation id (`PROCESS_AREAS`). -/
def areaRids : List (UInt32 × String) :=
  [(80, "IArea"), (81, "QArea"), (82, "MArea"), (84, "S7Timers"), (83, "S7Counters")]

/-- Data blocks, FBs and UDTs (`_BLOCK_CLASS_IDS`). -/
def blockClassIds : List UInt32 := [2574, 2578, 3932]

/-- `_BlockComments.for_block` over the documents of a block: the interface is the first
    `DebugInfo IntfDesc`, else the first `IntfDesc` (`BlockInterface.from_streams`). -/
def forBlockStreams (streams : List PresetStream) : Except String BlockComments := do
  let interface ← match ["DebugInfo IntfDesc", "IntfDesc"].findSome? fun kind =>
      streams.find? (·.preset.kind == kind) with
    | some stream => BlockInterface.fromXml stream.text
    | none => pure emptyInterface
  let docs ← documentsOf streams "LineComm"
  pure { interface, lineComments := lineComments docs "Path" }

/-- `_BlockComments.for_area` over the documents of a process area. -/
def forAreaStreams (streams : List PresetStream) : Except String BlockComments := do
  let interface ← BlockInterface.fromTagXml
    ((streams.filter (·.preset.kind == "IntfDescTag")).map (·.text))
  let docs ← documentsOf streams "TagLineComm"
  pure { interface, lineComments := lineComments docs "RefID" }

/-- What `CommentCollector` holds: the data blocks in the order first seen, and the
    documents of blocks and areas, a later one replacing an earlier one in place. -/
structure Collector where
  roots : List String := []
  blocks : List (String × BlockComments) := []
  areas : List (UInt32 × BlockComments) := []

/-- An object `add` takes: a process area, or a data block, FB or UDT with a name. -/
structure Candidate where
  relationId : UInt32
  classId : UInt32
  name : String
  /-- A process area, whatever its class. -/
  area : Bool
  /-- A data block, which `resolve` starts from. -/
  root : Bool
  /-- The bytes of `attributes`, empty for one the object lacks. -/
  documents : List ByteArray

/-- The object as `add` takes it, or `none` when `add` passes it over. -/
def candidate (o : ExploredObject) : Option Candidate :=
  let rid := o.relationId
  let raw (id : UInt32) := ((o.attributes.find? (·.1 == id)).map (·.2)).getD .empty
  let name := objectName (raw 233)
  let area := areaRids.any (·.1 == rid)
  if !area && !(name != "" && blockClassIds.contains o.classId) then none
  else some { relationId := rid, classId := o.classId, name, area,
              root := o.classId == 2574 && rid &&& 0xFFFF0000 == 0x8A0E0000,
              documents := attributes.map raw }

/-- The objects `add` takes from the items of an EXPLORE reply, in the order it takes them. -/
def candidates (items : List Item) : List Candidate :=
  (breadthFirst (items.length + 1) (objectsOf items)).filterMap candidate

/-- `CommentCollector.add` for one object it takes. -/
def Collector.addCandidate (dictionaries : List ByteArray) (c : Collector) (o : Candidate) :
    Collector :=
  let c := if o.root && !c.roots.contains o.name then { c with roots := c.roots ++ [o.name] } else c
  let streams := o.documents.flatMap (presetStreams dictionaries)
  if streams.isEmpty then c
  else if o.area then
    match forAreaStreams streams with
    | .ok b =>
      if c.areas.any (·.1 == o.relationId) then
        { c with areas := c.areas.map fun (k, v) => if k == o.relationId then (k, b) else (k, v) }
      else { c with areas := c.areas ++ [(o.relationId, b)] }
    | .error _ => c
  else
    match forBlockStreams streams with
    | .ok b => { c with blocks := dictSet c.blocks o.name b }
    | .error _ => c

/-- `CommentCollector.add` for the items of an EXPLORE reply. -/
def Collector.add (dictionaries : List ByteArray) (c : Collector) (items : List Item) : Collector :=
  (candidates items).foldl (Collector.addCandidate dictionaries) c

/-- `CommentCollector.resolve`. -/
def Collector.resolve (c : Collector) (limits : Limits := {}) : Except String Resolved :=
  Comments.resolve limits c.blocks c.roots
    (c.areas.filterMap fun (rid, b) => (areaRids.find? (·.1 == rid)).map fun (_, n) => (n, b))

/-- `collect_comments`: the comments of the program's EXPLORE reply. -/
def collect (dictionaries : List ByteArray) (items : List Item) (limits : Limits := {}) :
    Except String Resolved :=
  (Collector.add dictionaries {} items).resolve limits

/-! ## Properties -/

theorem breadthFirst_nil (fuel : Nat) : breadthFirst fuel [] = [] := by
  cases fuel <;> rfl

/-- Every object of the first level comes first, in order. -/
theorem breadthFirst_prefix (fuel : Nat) (level : List ExploredObject) (h : level ≠ []) :
    ∃ rest, breadthFirst (fuel + 1) level = level ++ rest := by
  cases level with
  | nil => exact absurd rfl h
  | cons o os => exact ⟨_, rfl⟩

/-- `add` passes over an object that is no process area and has no name. -/
theorem candidate_unnamed (o : ExploredObject) (ha : areaRids.any (·.1 == o.relationId) = false)
    (hn : objectName (((o.attributes.find? (·.1 == 233)).map (·.2)).getD .empty) = "") :
    candidate o = none := by
  simp [candidate, ha, hn]

/-- A data block `add` takes is a root exactly when its relation id is in the DB area. -/
theorem candidate_root (o : ExploredObject) (c : Candidate) (h : candidate o = some c) :
    c.root = (o.classId == 2574 && o.relationId &&& 0xFFFF0000 == 0x8A0E0000) := by
  simp only [candidate] at h
  split at h
  · cases h
  · cases h; rfl

/-- Two bytes outside the surrogate range are one character. -/
theorem utf16be_pair (h l : UInt8) (hu : isHigh (h.toNat * 256 + l.toNat) = false)
    (hl : isLow (h.toNat * 256 + l.toNat) = false) :
    utf16be [h, l] = [Char.ofNat (h.toNat * 256 + l.toNat)] := by
  simp [utf16be, units16, utf16Units, hu, hl]

/-- A byte left over is U+FFFD. -/
theorem utf16be_odd (b : UInt8) : utf16be [b] = ['\uFFFD'] := by
  simp [utf16be, units16, utf16Units]

theorem setAttribute_keys_nodup (attributes : List (UInt32 × ByteArray)) (id : UInt32)
    (value : ByteArray) (h : (attributes.map (·.1)).Nodup) :
    ((setAttribute attributes id value).map (·.1)).Nodup := by
  unfold setAttribute
  split
  · simpa [List.map_map, Function.comp_def, apply_ite] using h
  · rename_i hn
    simp only [List.map_append, List.map_cons, List.map_nil]
    refine List.nodup_append.mpr ⟨h, by simp, ?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb
    subst hb
    simp only [List.mem_map] at ha
    obtain ⟨⟨k, v⟩, hm, rfl⟩ := ha
    intro heq
    exact hn (List.any_eq_true.mpr ⟨(k, v), hm, by simpa using heq⟩)

end LeanS7CommPlus.Comments
