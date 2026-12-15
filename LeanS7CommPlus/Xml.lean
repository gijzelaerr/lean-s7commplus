/-!
# XML documents

Controllers describe comments, block interfaces and a block's IdentES as small XML
documents (inflated with `LeanS7CommPlus.Inflate`). s7commplus reads them with Python's
`xml.etree.ElementTree.fromstring`, which is expat with namespace processing. `document`
reads the subset of XML 1.0 those documents use and gives the tree ElementTree gives:
each element's tag, its attributes in document order, its `text` (the character data
before its first child) and its `tail` (the character data after it, inside its parent).

It follows expat where it accepts:

- `\r\n` and a lone `\r` become `\n` everywhere; in an attribute value a literal tab or
  newline becomes a space, a character reference does not;
- the references `&lt;` `&gt;` `&amp;` `&quot;` `&apos;`, `&#N;` and `&#xN;` (lower-case
  `x`) to a character XML allows; any other reference is refused;
- comments and CDATA sections in content; a comment may not contain `--`; character data
  may not contain `]]>`; an attribute value may not contain `<`;
- an XML declaration with version 1.0, an optional UTF-8 encoding and an optional
  standalone, and comments and white space around the root element;
- namespaces as ElementTree's parser handles them: `xmlns` and `xmlns:p` declarations are
  taken out of the attributes, and a name in a namespace becomes `{URI}local` (an attribute
  without a prefix is in none); an unbound prefix is refused. Controller interface documents
  put their `<Values>` in a default namespace;
- a duplicate attribute, a mismatched end tag, text outside the root and characters XML
  does not allow are refused.

It refuses, where expat may accept: names with a character outside ASCII or with two colons,
declaring the `xml` or `xmlns` prefix or binding their URIs, processing instructions other
than the declaration, a document type declaration with more than a name, and an encoding other than UTF-8. None
of these has been seen in a controller document.
-/

namespace LeanS7CommPlus.Xml

/-- An element as ElementTree gives it. `text` and `tail` are `none` when there is no
    character data, as ElementTree's `None`. -/
structure Element where
  tag : String
  attrs : List (String × String) := []
  text : Option String := none
  children : List Element := []
  tail : Option String := none

def isSpace (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r'

/-- The ASCII characters a name may start with: letters and `_`. -/
def isNameStart (c : Char) : Bool := c.isAlpha || c == '_'

def isNameChar (c : Char) : Bool := isNameStart c || c.isDigit || c == '-' || c == '.'

/-- XML 1.0 `Char`. -/
def isXmlChar (c : Char) : Bool :=
  let n := c.toNat
  n == 9 || n == 10 || n == 13 || (0x20 ≤ n && n ≤ 0xD7FF) || (0xE000 ≤ n && n ≤ 0xFFFD) ||
    (0x10000 ≤ n && n ≤ 0x10FFFF)

/-- Line-end handling (XML 1.0 §2.11). -/
def normalizeNewlines : List Char → List Char
  | '\r' :: '\n' :: rest => '\n' :: normalizeNewlines rest
  | '\r' :: rest => '\n' :: normalizeNewlines rest
  | c :: rest => c :: normalizeNewlines rest
  | [] => []

/-- The value of a run of digits in `base`, `none` when it is empty or has another character. -/
def digitsValue (base : Nat) (ds : List Char) : Option Nat :=
  if ds.isEmpty then none else
  ds.foldl (fun acc d => do
    let v ← acc
    let x ← if d.isDigit then some (d.toNat - '0'.toNat)
      else if base == 16 && 'a' ≤ d && d ≤ 'f' then some (d.toNat - 'a'.toNat + 10)
      else if base == 16 && 'A' ≤ d && d ≤ 'F' then some (d.toNat - 'A'.toNat + 10)
      else none
    pure (v * base + x)) (some 0)

def predefined : List Char → Option Char
  | ['l', 't'] => some '<'
  | ['g', 't'] => some '>'
  | ['a', 'm', 'p'] => some '&'
  | ['q', 'u', 'o', 't'] => some '"'
  | ['a', 'p', 'o', 's'] => some '\''
  | _ => none

/-- The character a reference stands for, from what is between `&` and `;`. -/
def reference (body : List Char) : Except String Char :=
  let code := match body with
    | '#' :: 'x' :: ds => digitsValue 16 ds
    | '#' :: ds => digitsValue 10 ds
    | _ => none
  match body with
  | '#' :: _ =>
    match code with
    | some n =>
      let c := Char.ofNat n
      if c.toNat == n && isXmlChar c then .ok c
      else .error "reference to a character XML does not allow"
    | none => .error "malformed character reference"
  | _ =>
    match predefined body with
    | some c => .ok c
    | none => .error "undefined entity"

/-- Replace the references in a run of character data or an attribute value. `inside` holds
    the reversed characters of a reference after its `&`. -/
def refsGo : List Char → Option (List Char) → Except String (List Char)
  | [], none => .ok []
  | [], some _ => .error "unterminated reference"
  | '&' :: rest, none => refsGo rest (some [])
  | c :: rest, none => (c :: ·) <$> refsGo rest none
  | ';' :: rest, some body => do
    let c ← reference body.reverse
    (c :: ·) <$> refsGo rest none
  | c :: rest, some body => refsGo rest (some (c :: body))

def references (cs : List Char) : Except String (List Char) := refsGo cs none

/-- Escape `&`, `<`, `>` and `"` as references. -/
def escape : List Char → List Char
  | '&' :: rest => '&' :: 'a' :: 'm' :: 'p' :: ';' :: escape rest
  | '<' :: rest => '&' :: 'l' :: 't' :: ';' :: escape rest
  | '>' :: rest => '&' :: 'g' :: 't' :: ';' :: escape rest
  | '"' :: rest => '&' :: 'q' :: 'u' :: 'o' :: 't' :: ';' :: escape rest
  | c :: rest => c :: escape rest
  | [] => []

theorem references_escape (cs : List Char) : references (escape cs) = .ok cs := by
  unfold references
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    by_cases ha : c = '&'
    · subst ha; simp [escape, refsGo, reference, predefined, ih, Functor.map, Except.map, bind, Except.bind]
    by_cases hl : c = '<'
    · subst hl; simp [escape, refsGo, reference, predefined, ih, Functor.map, Except.map, bind, Except.bind]
    by_cases hg : c = '>'
    · subst hg; simp [escape, refsGo, reference, predefined, ih, Functor.map, Except.map, bind, Except.bind]
    by_cases hq : c = '"'
    · subst hq; simp [escape, refsGo, reference, predefined, ih, Functor.map, Except.map, bind, Except.bind]
    have he : escape (c :: rest) = c :: escape rest := by
      rw [escape.eq_def]; split <;> first | rfl | simp_all
    rw [he]
    have hr : refsGo (c :: escape rest) none = (c :: ·) <$> refsGo (escape rest) none := by
      conv => lhs; unfold refsGo
      split <;> simp_all
    rw [hr, ih]; rfl

theorem normalizeNewlines_noCR (cs : List Char) : '\r' ∉ normalizeNewlines cs := by
  induction cs using normalizeNewlines.induct <;> simp_all [normalizeNewlines, eq_comm]

/-- Does `cs` contain `]]>`? -/
def hasCDataEnd : List Char → Bool
  | ']' :: ']' :: '>' :: _ => true
  | _ :: rest => hasCDataEnd rest
  | [] => false

/-- An ASCII name without a colon at the start of `cs`. -/
def ncName (cs : List Char) : Option (List Char × List Char) :=
  match cs with
  | c :: rest =>
    if isNameStart c then some (c :: rest.takeWhile isNameChar, rest.dropWhile isNameChar) else none
  | [] => none

/-- A name at the start of `cs`: ASCII, with at most one colon between two parts. -/
def name (cs : List Char) : Except String (String × List Char) :=
  match ncName cs with
  | none => .error "name expected"
  | some (p, after) =>
    match after with
    | ':' :: rest =>
      match ncName rest with
      | some (l, ':' :: _) => let _ := l; .error "a name with two colons is not supported"
      | some (l, after) => .ok (String.ofList (p ++ ':' :: l), after)
      | none => .error "name expected after a prefix"
    | _ => .ok (String.ofList p, after)

def skipSpaces (cs : List Char) : List Char := cs.dropWhile isSpace

/-- A quoted attribute value: literal tabs and newlines become spaces, then references are
    replaced. -/
def attrValue (cs : List Char) : Except String (String × List Char) :=
  match cs with
  | q :: rest =>
    if q == '"' || q == '\'' then
      let raw := rest.takeWhile (· != q)
      match rest.dropWhile (· != q) with
      | _ :: after =>
        if raw.contains '<' then .error "'<' in an attribute value" else do
          let v ← references (raw.map fun c => if c == '\t' || c == '\n' then ' ' else c)
          pure (String.ofList v, after)
      | [] => .error "unterminated attribute value"
    else .error "quoted attribute value expected"
  | [] => .error "attribute value expected"

/-- The attributes of a start tag, up to `>` or `/>`. Each must follow white space. -/
def attributes : Nat → List Char → List (String × String) →
    Except String (List (String × String) × List Char)
  | 0, _, _ => .error "input exhausted"
  | fuel + 1, cs, acc =>
    let after := skipSpaces cs
    match after with
    | '>' :: _ | '/' :: _ => .ok (acc.reverse, after)
    | _ =>
      if after.length == cs.length then .error "white space expected before an attribute" else do
      let (n, s) ← name after
      if acc.any (·.1 == n) then .error "duplicate attribute" else
      match skipSpaces s with
      | '=' :: s => do
        let (v, s) ← attrValue (skipSpaces s)
        attributes fuel s ((n, v) :: acc)
      | _ => .error "'=' expected"

/-- A start tag's attributes have distinct names, as XML requires. -/
theorem attributes_nodup (fuel : Nat) (cs : List Char) (acc as : List (String × String)) (rest : List Char)
    (hacc : (acc.map (·.1)).Nodup) (h : attributes fuel cs acc = .ok (as, rest)) :
    (as.map (·.1)).Nodup := by
  induction fuel generalizing cs acc with
  | zero => simp [attributes] at h
  | succ fuel ih =>
    unfold attributes at h
    simp only at h
    split at h
    case h_1 | h_2 =>
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      rw [List.map_reverse]
      exact List.pairwise_reverse.mpr (hacc.imp Ne.symm)
    case h_3 =>
      split at h
      · simp at h
      · cases hn : name (skipSpaces cs) with
        | error => simp [hn, bind, Except.bind] at h
        | ok r =>
          obtain ⟨n, s⟩ := r
          simp only [hn, bind, Except.bind] at h
          split at h
          · simp at h
          · rename_i hdup
            split at h
            · rename_i s1 _; cases hv : attrValue (skipSpaces s1) with
              | error => simp [hv] at h
              | ok r =>
                obtain ⟨v, s'⟩ := r
                simp only [hv] at h
                refine ih _ _ ?_ h
                simp only [List.map_cons, List.nodup_cons]
                refine ⟨?_, hacc⟩
                intro hm
                apply hdup
                obtain ⟨x, hx, hxe⟩ := List.mem_map.mp hm
                exact List.any_eq_true.mpr ⟨x, hx, by simp [hxe]⟩
            · simp at h

/-- A comment after `<!--`, up to and past `-->`. -/
def comment : List Char → Except String (List Char)
  | '-' :: '-' :: '>' :: rest => .ok rest
  | '-' :: '-' :: _ => .error "'--' in a comment"
  | _ :: rest => comment rest
  | [] => .error "unterminated comment"

/-- A CDATA section after `<![CDATA[`, up to and past `]]>`. -/
def cdata : List Char → List Char → Except String (List Char × List Char)
  | ']' :: ']' :: '>' :: rest, acc => .ok (acc.reverse, rest)
  | c :: rest, acc => cdata rest (c :: acc)
  | [], _ => .error "unterminated CDATA section"

def appendData (o : Option String) (d : List Char) : Option String :=
  if d.isEmpty then o else some (o.getD "" ++ String.ofList d)

/-- Add character data where ElementTree puts it: the element's text before its first child,
    the last child's tail after it. `children` is reversed. -/
def addData (text : Option String) (children : List Element) (d : List Char) :
    Option String × List Element :=
  match children with
  | [] => (appendData text d, [])
  | c :: cs => (text, { c with tail := appendData c.tail d } :: cs)

def xmlNamespace : String := "http://www.w3.org/XML/1998/namespace"
def xmlnsNamespace : String := "http://www.w3.org/2000/xmlns/"

/-- The namespace declarations of a start tag added to `env` (prefix to URI, `""` for the
    default namespace). Unbinding a prefix, declaring `xml` or `xmlns`, and binding a reserved
    URI are refused. -/
def declare (env : List (String × String)) (attrs : List (String × String)) :
    Except String (List (String × String)) :=
  attrs.foldlM (fun env (n, v) =>
    if n == "xmlns" then
      if v == xmlNamespace || v == xmlnsNamespace then .error "reserved namespace URI"
      else .ok (("", v) :: env)
    else if n.startsWith "xmlns:" then
      let p := String.ofList (n.toList.drop 6)
      if p == "xml" || p == "xmlns" then .error "reserved prefix"
      else if v.isEmpty then .error "a prefix cannot be unbound"
      else if v == xmlNamespace || v == xmlnsNamespace then .error "reserved namespace URI"
      else .ok ((p, v) :: env)
    else .ok env) env

/-- A name as ElementTree gives it: `{URI}local` in a namespace, `local` otherwise. An
    attribute without a prefix is in no namespace. -/
def expand (env : List (String × String)) (isElement : Bool) (qname : String) :
    Except String String :=
  match qname.splitOn ":" with
  | [local_] =>
    if !isElement then .ok local_ else
    match env.find? (·.1 == "") with
    | some (_, uri) => .ok (if uri.isEmpty then local_ else "{" ++ uri ++ "}" ++ local_)
    | none => .ok local_
  | [p, local_] =>
    if p == "xml" then .ok ("{" ++ xmlNamespace ++ "}" ++ local_) else
    match env.find? (·.1 == p) with
    | some (_, uri) => .ok ("{" ++ uri ++ "}" ++ local_)
    | none => .error "unbound prefix"
  | _ => .error "invalid name"

def isDeclaration (n : String) : Bool := n == "xmlns" || n.startsWith "xmlns:"

mutual
/-- An element after its `<`, with the namespaces in scope. -/
def element : Nat → List (String × String) → List Char → Except String (Element × List Char)
  | 0, _, _ => .error "input exhausted"
  | fuel + 1, env, cs => do
    let (qname, s) ← name cs
    let (rawAttrs, s) ← attributes (s.length + 1) s []
    let env ← declare env rawAttrs
    let tag ← expand env true qname
    let attrs ← (rawAttrs.filter (!isDeclaration ·.1)).mapM fun (n, v) => do pure ((← expand env false n), v)
    if (attrs.map (·.1)).eraseDups.length != attrs.length then .error "duplicate attribute"
    match s with
    | '/' :: '>' :: rest => .ok ({ tag, attrs }, rest)
    | '>' :: rest => do
      let (text, children, rest) ← content fuel env qname none [] rest
      .ok ({ tag, attrs, text, children }, rest)
    | _ => .error "'>' expected"

/-- The content of `tag` up to and past its end tag. `children` is reversed. -/
def content : Nat → List (String × String) → String → Option String → List Element → List Char →
    Except String (Option String × List Element × List Char)
  | 0, _, _, _, _, _ => .error "input exhausted"
  | fuel + 1, env, tag, text, children, cs =>
    match cs with
    | '<' :: '/' :: rest => do
      let (n, s) ← name rest
      if n != tag then .error "mismatched end tag" else
      match skipSpaces s with
      | '>' :: after => .ok (text, children.reverse, after)
      | _ => .error "'>' expected"
    | '<' :: '!' :: '-' :: '-' :: rest => do
      let after ← comment rest
      content fuel env tag text children after
    | '<' :: '!' :: '[' :: 'C' :: 'D' :: 'A' :: 'T' :: 'A' :: '[' :: rest => do
      let (d, after) ← cdata rest []
      let (text, children) := addData text children d
      content fuel env tag text children after
    | '<' :: '!' :: _ => .error "markup declarations are not supported"
    | '<' :: '?' :: _ => .error "processing instructions are not supported"
    | '<' :: rest => do
      let (child, after) ← element fuel env rest
      content fuel env tag text (child :: children) after
    | [] => .error "unclosed element"
    | _ =>
      let raw := cs.takeWhile (· != '<')
      if hasCDataEnd raw then .error "']]>' in character data" else do
      let d ← references raw
      let (text, children) := addData text children d
      content fuel env tag text children (cs.dropWhile (· != '<'))
end

/-- White space and comments outside the root element. -/
def misc : Nat → List Char → Except String (List Char)
  | 0, _ => .error "input exhausted"
  | fuel + 1, cs =>
    match skipSpaces cs with
    | '<' :: '!' :: '-' :: '-' :: rest => do misc fuel (← comment rest)
    | after => .ok after

/-- `'1.0'` or `"1.0"` style quoted pseudo-attribute values of the declaration. -/
def declValue (cs : List Char) : Except String (List Char × List Char) :=
  match cs with
  | q :: rest =>
    if q == '"' || q == '\'' then
      match rest.dropWhile (· != q) with
      | _ :: after => .ok (rest.takeWhile (· != q), after)
      | [] => .error "unterminated declaration value"
    else .error "quoted value expected"
  | [] => .error "quoted value expected"

def pseudoAttr (key : List Char) (cs : List Char) : Option (Except String (List Char × List Char)) :=
  let s := skipSpaces cs
  if s.length != cs.length && key.isPrefixOf s then
    some (match skipSpaces (s.drop key.length) with
      | '=' :: v => declValue (skipSpaces v)
      | _ => .error "'=' expected")
  else none

/-- The XML declaration after `<?xml`, past `?>`. -/
def declaration (cs : List Char) : Except String (List Char) := do
  let (version, s) ← (pseudoAttr "version".toList cs).getD (.error "version expected")
  if version != "1.0".toList then .error "only XML 1.0 is supported" else
  let s ← match pseudoAttr "encoding".toList s with
    | some r => do
      let (enc, s) ← r
      if (String.ofList enc).toLower != "utf-8" then .error "only UTF-8 is supported" else pure s
    | none => pure s
  let s ← match pseudoAttr "standalone".toList s with
    | some r => do
      let (v, s) ← r
      if v != "yes".toList && v != "no".toList then .error "standalone must be yes or no" else pure s
    | none => pure s
  match skipSpaces s with
  | '?' :: '>' :: rest => pure rest
  | _ => .error "'?>' expected"

/-- A whole document, as `ElementTree.fromstring` reads it: the root element. -/
def document (input : String) : Except String Element := do
  let cs := normalizeNewlines input.toList
  if !cs.all isXmlChar then throw "a character XML does not allow"
  let fuel := cs.length + 1
  let cs ← match cs with
    | '<' :: '?' :: 'x' :: 'm' :: 'l' :: c :: rest =>
      if isSpace c then declaration (c :: rest) else throw "processing instructions are not supported"
    | _ => pure cs
  let cs ← misc fuel cs
  -- A document type declaration with only a name declares nothing (expat reads it as well).
  let cs ← match cs with
    | '<' :: '!' :: 'D' :: 'O' :: 'C' :: 'T' :: 'Y' :: 'P' :: 'E' :: c :: rest =>
      if isSpace c then do
        let (_, after) ← name (skipSpaces rest)
        match skipSpaces after with
        | '>' :: after => misc fuel after
        | _ => throw "document type declarations with an identifier or subset are not supported"
      else throw "markup declarations are not supported"
    | _ => pure cs
  match cs with
  | '<' :: '!' :: _ => throw "markup declarations are not supported"
  | '<' :: '?' :: _ => throw "processing instructions are not supported"
  | '<' :: rest => do
    let (root, after) ← element fuel [] rest
    match ← misc fuel after with
    | [] => pure root
    | _ => throw "junk after the root element"
  | [] => throw "no element found"
  | _ => throw "syntax error"

mutual
/-- The element and its descendants in document order (`Element.iter()`). -/
def Element.descendants : Element → List Element
  | e@⟨_, _, _, cs, _⟩ => e :: Element.descendantsList cs
def Element.descendantsList : List Element → List Element
  | [] => []
  | c :: cs => c.descendants ++ Element.descendantsList cs
end

def Element.attr (e : Element) (key : String) : Option String :=
  (e.attrs.find? (·.1 == key)).map (·.2)

end LeanS7CommPlus.Xml
