import LeanS7CommPlus.Xml

/-!
# Block interfaces

A block answers an EXPLORE of its interface attribute with a `<BlockInterface>` document
(`DebugInfo IntfDesc` or `IntfDesc` dictionary). s7commplus reads it into a member tree
(`BlockInterface.from_xml` in s7commplus/block_interface.py): `fromXml` here reads it the
same way, with the same expansion limits, and `fromTagXml` reads a process area's
`IntfDescTag` documents (`from_tag_xml`). `resolveIdPath` turns a `LineComm` id path such as
`60:51[2]` into member names (`resolve_id_path`).

s7commplus reads numbers with Python's `int()`. `pyInt` follows it for ASCII input
(surrounding white space, a sign, `_` between digits, a `0x` prefix in base 16) and refuses a
number with a character outside ASCII, which `int()` may accept (other scripts' digits,
Unicode white space). Likewise a path segment and `isdecimal()` take ASCII digits only.
-/

namespace LeanS7CommPlus.BlockInterface

/-! ## Python's `int()` -/

def isPyAsciiSpace (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r' || c.toNat == 0x0b || c.toNat == 0x0c ||
    (0x1c ≤ c.toNat && c.toNat ≤ 0x1f)

def digitOf (base : Nat) (c : Char) : Option Nat :=
  let v := if c.isDigit then some (c.toNat - '0'.toNat)
    else if 'a' ≤ c && c ≤ 'z' then some (c.toNat - 'a'.toNat + 10)
    else if 'A' ≤ c && c ≤ 'Z' then some (c.toNat - 'A'.toNat + 10)
    else none
  v.bind fun d => if d < base then some d else none

/-- Digits with single underscores between them: `digit (_? digit)*`. -/
def pyDigits (base : Nat) : List Char → Option Nat
  | [] => none
  | c :: rest => do
    let d ← digitOf base c
    go rest d
where
  go : List Char → Nat → Option Nat
    | [], acc => some acc
    | '_' :: c :: rest, acc => do go rest (acc * base + (← digitOf base c))
    | c :: rest, acc => do go rest (acc * base + (← digitOf base c))

/-- `int(text, base)` for base 10 or 16, `none` where Python raises `ValueError` or where
    the text has a character outside ASCII. -/
def pyInt (text : String) (base : Nat := 10) : Option Int := do
  let cs := text.toList
  if cs.any (·.toNat ≥ 0x80) then none else
  let cs := ((cs.dropWhile isPyAsciiSpace).reverse.dropWhile isPyAsciiSpace).reverse
  let (negative, cs) := match cs with
    | '-' :: rest => (true, rest)
    | '+' :: rest => (false, rest)
    | _ => (false, cs)
  let magnitude ← match base, cs with
    | 16, '0' :: x :: rest =>
      if x == 'x' || x == 'X' then
        match rest with
        | '_' :: rest => pyDigits 16 rest
        | _ => pyDigits 16 rest
      else pyDigits 16 cs
    | _, _ => pyDigits base cs
  pure (if negative then -(magnitude : Int) else magnitude)

/-! ## Members -/

/-- A member of an interface (`Member` in s7commplus). -/
structure Member where
  name : String
  dataType : String
  lid : Int
  offset : Int
  rid : Int
  sect : String := ""
  fields : List Member := []
  id : Int := 0
  referencedType : Option String := none

/-- `Array\[[^\]]*\] of ` at the start of `s`: the length of the match and the text between
    the brackets. -/
def arrayPrefix (s : String) : Option (Nat × List Char) :=
  let cs := s.toList
  if "Array[".toList.isPrefixOf cs then
    let rest := cs.drop 6
    let bounds := rest.takeWhile (· != ']')
    if "] of ".toList.isPrefixOf (rest.drop bounds.length) then some (6 + bounds.length + 5, bounds)
    else none
  else none

/-- `str.strip('"')`. -/
def stripQuotes (cs : List Char) : List Char :=
  ((cs.dropWhile (· == '"')).reverse.dropWhile (· == '"')).reverse

/-- The type of a member or of each element of an array member (`Member.element_type`). -/
def elementType (dataType : String) : String :=
  let skip := (arrayPrefix dataType).map (·.1) |>.getD 0
  String.ofList (stripQuotes (dataType.toList.drop skip))

/-- `(?:Array\[.*\] of )?"([^"]+)"` matched against the whole string: the quoted name. -/
def typeBlock (dataType : String) : Option String :=
  let cs := dataType.toList
  match cs.reverse with
  | '"' :: revRest =>
    let nameRev := revRest.takeWhile (· != '"')
    match revRest.drop nameRev.length with
    | '"' :: revPrefix =>
      if nameRev.isEmpty then none else
      let pre := revPrefix.reverse
      let ok := pre.isEmpty ||
        ("Array[".toList.isPrefixOf pre && "] of ".toList.reverse.isPrefixOf revPrefix &&
          pre.length ≥ 11 && !((pre.drop 6).take (pre.length - 11)).contains '\n')
      if ok then some (String.ofList nameRev.reverse) else none
    | _ => none
  | _ => none

/-- The block or library type a member is typed with (`Member.typed_block`). -/
def Member.typedBlock (m : Member) : Option String :=
  match m.referencedType with
  | some t => if t.isEmpty then typeBlock m.dataType else some t
  | none => typeBlock m.dataType

/-- The SoftDataType names s7commplus gives an elementary member's RID `0x0200_00XX`
    (`SOFTDATATYPE`, from thomas-v2/S7CommPlusDriver Core/Softdatatype.cs, partly confirmed
    on an S7-1500 FW V2.9). -/
def softDataTypes : List (Nat × String) := [
  (0, "Void"), (1, "Bool"), (2, "Byte"), (3, "Char"), (4, "Word"), (5, "Int"), (6, "DWord"),
  (7, "DInt"), (8, "Real"), (9, "Date"), (10, "TimeOfDay"), (11, "Time"), (12, "S5Time"),
  (13, "S5Count"), (14, "DateAndTime"), (15, "InternetTime"), (16, "Array"), (17, "Struct"),
  (18, "EndStruct"), (19, "String"), (20, "Pointer"), (21, "MultiFB"), (22, "Any"),
  (23, "BlockFB"), (24, "BlockFC"), (25, "BlockDB"), (26, "BlockSDB"), (28, "Counter"),
  (29, "Timer"), (30, "IEC_COUNTER"), (31, "IEC_TIMER"), (37, "BlockUDT"), (40, "BBool"),
  (48, "LReal"), (49, "ULInt"), (50, "LInt"), (51, "LWord"), (52, "USInt"), (53, "UInt"),
  (54, "UDInt"), (55, "SInt"), (61, "WChar"), (62, "WString"), (63, "Variant"), (64, "LTime"),
  (65, "LTimeOfDay"), (66, "LDT"), (67, "DTL"), (68, "IEC_LTIMER"), (69, "IEC_SCOUNTER"),
  (70, "IEC_DCOUNTER"), (71, "IEC_LCOUNTER"), (72, "IEC_UCOUNTER"), (73, "IEC_USCOUNTER"),
  (74, "IEC_UDCOUNTER"), (75, "IEC_ULCOUNTER"), (96, "Remote"), (97, "ErrorStruct"),
  (98, "NREF"), (101, "CREF"), (128, "AOM_IDENT"), (129, "EVENT_ANY"), (130, "EVENT_ATT"),
  (134, "EVENT_HWINT"), (144, "HW_ANY"), (145, "HW_IOSYSTEM"), (146, "HW_DPMASTER"),
  (147, "HW_DEVICE"), (148, "HW_DPSLAVE"), (149, "HW_IO"), (150, "HW_MODULE"),
  (151, "HW_SUBMODULE"), (152, "HW_HSC"), (153, "HW_PWM"), (154, "HW_PTO"),
  (155, "HW_INTERFACE"), (156, "HW_IEPORT"), (160, "OB_ANY"), (161, "OB_DELAY"),
  (162, "OB_TOD"), (163, "OB_CYCLIC"), (164, "OB_ATT"), (168, "CONN_ANY"), (169, "CONN_PRG"),
  (170, "CONN_OUC"), (171, "CONN_R_ID"), (173, "PORT"), (174, "RTM"), (175, "PIP"),
  (192, "OB_PCYCLE"), (193, "OB_HWINT"), (195, "OB_DIAG"), (196, "OB_TIMEERROR"),
  (197, "OB_STARTUP"), (200, "OPC_UA_LocalizedTextEncodingMask"),
  (201, "OPC_UA_ByteStringActualLength"), (208, "DB_ANY"), (209, "DB_WWW"), (210, "DB_DYN")]

theorem softDataTypes_ids_unique : (softDataTypes.map (·.1)).Nodup := by decide

def hexDigitsUpper (n : Nat) : List Char :=
  (Nat.toDigits 16 n).map Char.toUpper

/-- Python `f"0x{rid:08X}"`: the sign counts toward the width. -/
def ridText (rid : Int) : String :=
  let digits := hexDigitsUpper rid.natAbs
  if rid < 0 then
    "0x-" ++ String.ofList (List.replicate (7 - digits.length) '0' ++ digits)
  else "0x" ++ String.ofList (List.replicate (8 - digits.length) '0' ++ digits)

/-! ## The element tree with identities

s7commplus tells parts apart by object identity (`id(part)`); here every element gets its
preorder index. -/

structure Node where
  idx : Nat
  tag : String
  attrs : List (String × String)
  children : List Node

mutual
def number : Xml.Element → Nat → Node × Nat
  | ⟨tag, attrs, _, children, _⟩, n =>
    let (cs, n') := numberList children (n + 1)
    (⟨n, tag, attrs, cs⟩, n')
def numberList : List Xml.Element → Nat → List Node × Nat
  | [], n => ([], n)
  | e :: es, n =>
    let (x, n) := number e n
    let (xs, n) := numberList es n
    (x :: xs, n)
end

def Node.get (e : Node) (key : String) : Option String :=
  (e.attrs.find? (·.1 == key)).map (·.2)

def Node.getD (e : Node) (key dflt : String) : String := (e.get key).getD dflt

/-- `findall("tag")`: the children with the tag. -/
def Node.childrenTagged (e : Node) (tag : String) : List Node :=
  e.children.filter (·.tag == tag)

/-- `findall("a/b/...")`. -/
def Node.findall (e : Node) : List String → List Node
  | [] => [e]
  | t :: ts => (e.childrenTagged t).flatMap (·.findall ts)

/-- `find("a/b")`: the first of `findall`. -/
def Node.find (e : Node) (path : List String) : Option Node := (e.findall path).head?

mutual
def Node.size : Node → Nat
  | ⟨_, _, _, cs⟩ => 1 + Node.sizeList cs
def Node.sizeList : List Node → Nat
  | [] => 0
  | c :: cs => c.size + Node.sizeList cs
end

/-! ## Reading an interface -/

structure Limits where
  maxMembers : Nat := 250000
  maxDepth : Nat := 64

/-- The number of members taken so far, or the error s7commplus raises. -/
abbrev M := StateT Nat (Except String)

def need {α : Type} (o : Option α) (what : String) : M α :=
  match o with
  | some a => pure a
  | none => throw s!"invalid literal for int(): {what}"

/-- `_member_type`. -/
def memberType (m : Node) (target : Option Node) : String :=
  match m.get "Type" with
  | some t => if t.isEmpty then fallback else t
  | none => fallback
where
  fallback : String :=
    if (target.bind (·.get "Kind")) == some "Structure" then "Struct" else
    match pyInt (let r := m.getD "RID" "0"; if r.isEmpty then "0" else r) 16 with
    | none => ""
    | some rid =>
      let low32 := (rid % 0x100000000).toNat
      if low32 &&& 0xFFFF0000 == 0x02000000 then
        let id := low32 &&& 0xFFFF
        ((softDataTypes.find? (·.1 == id)).map (·.2)).getD s!"SoftType#{id}"
      else ridText rid

/-- `_subpart`: the part a member's `SubPartIndex` selects, unless it is out of range or
    already being expanded. -/
def subpart (m : Node) (subparts : List Node) (seen : List Nat) : M (Option Node) := do
  let idx ← need (pyInt (m.getD "SubPartIndex" "-1")) "SubPartIndex"
  if idx < 0 then return none
  match subparts[idx.toNat]? with
  | some p => return (if seen.contains p.idx then none else some p)
  | none => return none

/-- The `<Member>` children of `containers` that carry a RID (`_build_members`). -/
def memberNodes (containers : List Node) : List Node :=
  containers.flatMap fun c => (c.childrenTagged "Member").filter fun m => (m.get "RID").isSome

def sectionName (kind : String) : Option String :=
  if kind.endsWith "Section" then some (String.ofList (kind.toList.take (kind.length - 7))) else none

mutual
/-- `_parse_source_part`. -/
def sourcePart (L : Limits) : Nat → Node → String → List Nat → M (List Member)
  | 0, _, _, _ => throw "input exhausted"
  | fuel + 1, part, sect, seen => do
    let subparts := ((part.find ["SubParts"]).map (·.children)).getD []
    let members ← buildMemberList L fuel (memberNodes (part.findall ["Payload", "Root"])) sect subparts seen
    let (sections, read) ← sectionHeaders L fuel (part.findall ["Payload", "Root", "Member"]) subparts seen []
    let rest ← unreadSections L fuel subparts subparts seen read
    pure (members ++ sections ++ rest)

/-- The section headers of an FB, FC or OB, in order. -/
def sectionHeaders (L : Limits) : Nat → List Node → List Node → List Nat → List Nat →
    M (List Member × List Nat)
  | 0, _, _, _, _ => throw "input exhausted"
  | _ + 1, [], _, _, read => pure ([], read)
  | fuel + 1, header :: headers, subparts, seen, read => do
    if (header.get "RID").isSome then
      return ← sectionHeaders L fuel headers subparts seen read
    let own ← buildMemberList L fuel (memberNodes [header]) (header.getD "Name" "") subparts seen
    let target ← subpart header subparts seen
    let (fromPart, read) ← match target with
      | some t =>
        match sectionName (t.getD "Kind" "") with
        | some name =>
          if read.contains t.idx then pure ([], read) else do
          let ms ← buildMemberList L fuel (memberNodes (t.findall ["Payload", "Member"])) name subparts seen
          pure (ms, t.idx :: read)
        | none => pure ([], read)
      | none => pure ([], read)
    let (more, read) ← sectionHeaders L fuel headers subparts seen read
    pure (own ++ fromPart ++ more, read)

/-- The section parts no header selected. -/
def unreadSections (L : Limits) : Nat → List Node → List Node → List Nat → List Nat → M (List Member)
  | 0, _, _, _, _ => throw "input exhausted"
  | _ + 1, [], _, _, _ => pure []
  | fuel + 1, sp :: sps, subparts, seen, read => do
    let here ← match sectionName (sp.getD "Kind" "") with
      | some name =>
        if read.contains sp.idx then pure []
        else buildMemberList L fuel (memberNodes (sp.findall ["Payload", "Member"])) name subparts seen
      | none => pure []
    let more ← unreadSections L fuel sps subparts seen read
    pure (here ++ more)

def buildMemberList (L : Limits) : Nat → List Node → String → List Node → List Nat → M (List Member)
  | 0, _, _, _, _ => throw "input exhausted"
  | _ + 1, [], _, _, _ => pure []
  | fuel + 1, m :: ms, sect, subparts, seen => do
    let x ← buildMember L fuel m sect subparts seen
    let xs ← buildMemberList L fuel ms sect subparts seen
    pure (x :: xs)

/-- `_build_member`. -/
def buildMember (L : Limits) : Nat → Node → String → List Node → List Nat → M Member
  | 0, _, _, _, _ => throw "input exhausted"
  | fuel + 1, m, sect, subparts, seen => do
    let used ← get
    if used == L.maxMembers then throw s!"Block interface expands to more than {L.maxMembers} members"
    set (used + 1)
    let target ← subpart m subparts seen
    let dataType := memberType m target
    let lid ← need (pyInt (m.getD "LID" "0")) "LID"
    let offset ← need (pyInt (m.getD "StdO" "0")) "StdO"
    let rid ← need (pyInt (let r := m.getD "RID" "0"; if r.isEmpty then "0" else r) 16) "RID"
    let fields ← memberFields L fuel target sect subparts seen
    let id ← need (pyInt (m.getD "ID" "0")) "ID"
    let referencedType := match target with
      | none => none
      | some t =>
        if (t.getD "Kind" "").isEmpty then
          match t.get "Block" with
          | some b => if b.isEmpty then none else some b
          | none => none
        else none
    pure { name := m.getD "Name" "", dataType, lid, offset, rid, sect, fields, id, referencedType }

/-- `_member_fields`. -/
def memberFields (L : Limits) : Nat → Option Node → String → List Node → List Nat → M (List Member)
  | 0, _, _, _, _ => throw "input exhausted"
  | _ + 1, none, _, _, _ => pure []
  | fuel + 1, some target, sect, subparts, seen => do
    if seen.length ≥ L.maxDepth then throw s!"Block interface nests deeper than {L.maxDepth} levels"
    let kind := target.getD "Kind" ""
    if kind.endsWith "Source" then
      sourcePart L fuel target sect (target.idx :: seen)
    else if kind == "Structure" then
      buildMemberList L fuel (memberNodes (target.findall ["Payload", "Member"])) sect subparts
        (target.idx :: seen)
    else pure []
end

/-- A read interface (`BlockInterface`): its members, the block it copies, the other types
    it mentions (sorted) and the kind of the block it copies. -/
structure Interface where
  members : List Member
  source : Option String
  references : List String
  kind : Option String

def descendantsTagged (e : Xml.Element) (tag : String) : List Xml.Element :=
  e.descendants.filter (·.tag == tag)

def insertSorted (xs : List String) (x : String) : List String :=
  if xs.contains x then xs else
  let (lo, hi) := xs.span (· < x)
  lo ++ x :: hi

/-- `BlockInterface.from_xml`. -/
def fromXml (text : String) (L : Limits := {}) : Except String Interface := do
  let root ← Xml.document text
  let tree := (number root 0).1
  let refs := (descendantsTagged root "Part").map (fun p => (p.attr "Block").getD "") ++
    (descendantsTagged root "ExternalType").map (fun p => (p.attr "Name").getD "") ++
    (descendantsTagged root "Member").filterMap (fun m => typeBlock ((m.attr "Type").getD ""))
  let primary := tree.find ["Part"]
  let refs := match primary with
    | some p => refs.filter (· != p.getD "Block" "")
    | none => refs
  let refs := refs.filter (· != "")
  let (primary, source, kind, refs) := match primary with
    | some p =>
      if p.get "Kind" == some "Values" then
        match p.find ["SubParts", "Part"] with
        | some q =>
          match q.get "Block" with
          | some b =>
            if b.isEmpty then (some q, none, none, refs) else
            let k := q.get "Kind"
            if k == some "BlockSource" || k == some "DataTypeSource" then (some q, some b, k, refs.filter (· != b))
            else (some q, none, none, refs)
          | none => (some q, none, none, refs)
        | none => (none, none, none, refs)
      else (some p, none, none, refs)
    | none => (none, none, none, refs)
  let members ← match primary with
    | none => pure []
    | some p => do
      let fuel := (L.maxDepth + 2) * (tree.size + 4) * 4
      let (ms, _) ← (sourcePart L fuel p "" []).run 0
      pure ms
  pure { members, source, references := refs.foldl insertSorted [], kind }

/-- A tag of an `IntfDescTag` document: an `<Ident>` with a name and a decimal LID. -/
def tagLid (ident : Xml.Element) : Option Int :=
  let lid := (ident.attr "LID").getD ""
  if lid.isEmpty || !lid.all Char.isDigit then none else pyInt lid

def tagMember (ident : Xml.Element) : Option Member :=
  match ident.attr "Name", tagLid ident with
  | some name, some n =>
    if name.isEmpty then none else
    let udt := (ident.children.find? (·.tag == "UserDataType")).map (·.text.getD "")
    let dataType := match udt with
      | some u => if u.isEmpty then "" else "\"" ++ u ++ "\""
      | none => ""
    some { name, dataType, lid := n, offset := 0, rid := 0, id := n }
  | _, _ => none

def tagsOf (root : Xml.Element) : List Member :=
  (descendantsTagged root "Ident").filterMap tagMember

/-- `BlockInterface.from_tag_xml`: the tags of a process area's `IntfDescTag` documents. -/
def fromTagXml (texts : List String) : Except String Interface := do
  let roots ← texts.mapM Xml.document
  let tags := roots.flatMap tagsOf
  pure { members := tags, source := none, kind := none,
         references := (tags.filter (!·.dataType.isEmpty)).map (elementType ·.dataType) |>.foldl insertSorted [] }

/-! ## Id paths -/

/-- `\d{1,10}` (ASCII). -/
def isIdNumber (cs : List Char) : Bool := !cs.isEmpty && cs.length ≤ 10 && cs.all Char.isDigit

/-- A segment `ID` or `ID[i,j,...]`: the id and the index text with its brackets. -/
def idSegment (segment : String) : Option (Nat × String) := do
  let cs := segment.toList
  let idDigits := cs.takeWhile Char.isDigit
  if !isIdNumber idDigits then none
  let rest := cs.drop idDigits.length
  let id ← pyInt (String.ofList idDigits)
  match rest with
  | [] => pure (id.toNat, "")
  | '[' :: inner =>
    match inner.reverse with
    | ']' :: body =>
      let parts := (String.ofList body.reverse).splitOn ","
      if parts.all (fun p => isIdNumber (match p.toList with | '-' :: ds => ds | ds => ds)) then
        pure (id.toNat, String.ofList rest)
      else none
    | _ => none
  | _ => none

/-- `_resolve_id_path`: the dotted member names a `LineComm` path names, with the members of
    the types the interface does not embed in `types`. -/
def resolveIdPath (members : List Member) (path : String) (types : List (String × List Member)) :
    Option String := do
  let segments := path.splitOn ":"
  if segments.isEmpty then none
  let (names, _) ← segments.foldlM (fun (names, members) segment => do
    let (id, index) ← idSegment segment
    if id == 0 then none
    let entry ← members.find? (·.id == (id : Int))
    let pre := arrayPrefix entry.dataType
    let dimensions := match pre with
      | some (_, bounds) => bounds.count ',' + 1
      | none => 0
    if !index.isEmpty && index.toList.count ',' + 1 != dimensions then none
    let names := names ++ [entry.name ++ index]
    let after := String.ofList (entry.dataType.toList.drop ((pre.map (·.1)).getD 0))
    let next := if !entry.fields.isEmpty || after == "Struct" then entry.fields
      else
        let key := match entry.referencedType with
          | some t => if t.isEmpty then elementType entry.dataType else t
          | none => elementType entry.dataType
        ((types.find? (·.1 == key)).map (·.2)).getD []
    pure (names, next)) (([] : List String), members)
  pure (".".intercalate names)

end LeanS7CommPlus.BlockInterface

namespace LeanS7CommPlus.BlockInterface

/-! ## Properties -/

/-- A path names nothing in an empty member list. -/
theorem resolveIdPath_nil (path : String) (types : List (String × List Member)) :
    resolveIdPath [] path types = none := by
  unfold resolveIdPath
  cases h : path.splitOn ":" with
  | nil => simp
  | cons s ss =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.foldlM_cons, bind, Option.bind]
    cases idSegment s with
    | none => rfl
    | some r => simp [List.find?]

theorem typeBlock_quoted : typeBlock "\"Motor\"" = some "Motor" := by decide
theorem typeBlock_array : typeBlock "Array[0..1] of \"Motor\"" = some "Motor" := by decide
theorem typeBlock_unquoted : typeBlock "Int" = none := by decide
theorem typeBlock_bound_constant : typeBlock "Array[0..\"N\"] of Bool" = none := by decide
theorem elementType_array : elementType "Array[0..1, 0..2] of \"Motor\"" = "Motor" := by decide
theorem pyInt_examples :
    pyInt " 7 " = some 7 ∧ pyInt "+1_0" = some 10 ∧ pyInt "-3" = some (-3) ∧ pyInt "1__0" = none ∧
    pyInt "0x_2000001" 16 = some 0x2000001 ∧ pyInt "0x" 16 = none ∧ pyInt "" = none := by decide

theorem tagMember_id (ident : Xml.Element) (m : Member) (h : tagMember ident = some m) : m.id = m.lid := by
  unfold tagMember at h
  split at h
  · split at h
    · contradiction
    · simp only [Option.some.injEq] at h; subst h; rfl
  · contradiction

/-- Every tag of a process area has its LID as its id, the key of its `TagLineComm` comment. -/
theorem fromTagXml_id (texts : List String) (i : Interface) (h : fromTagXml texts = .ok i) :
    ∀ m ∈ i.members, m.id = m.lid := by
  unfold fromTagXml at h
  cases hm : texts.mapM Xml.document with
  | error e => simp [hm, bind, Except.bind] at h
  | ok roots =>
    simp only [hm, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    subst h
    intro m hmem
    simp only [List.mem_flatMap, tagsOf, List.mem_filterMap] at hmem
    obtain ⟨_, _, ident, _, hi⟩ := hmem
    exact tagMember_id ident m hi

end LeanS7CommPlus.BlockInterface
