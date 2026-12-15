import Lean
import LeanS7CommPlus

open Lean

/-- Axioms a claimed theorem may depend on. Anything else (notably `sorryAx`) fails the audit. -/
def allowedAxioms : List Name := [`propext, `Classical.choice, `Quot.sound]

/-- Theorems the documentation relies on without naming them in a recognizable form
    (no underscore) or that are cited by name in reports rather than the docs. Each must
    exist as a theorem. Names that the docs do cite as `Namespace.name_with_underscore`
    are discovered from the docs themselves (see `docTheoremNames`). -/
def explicitTheorems : List Name := []

/-- Documentation files whose backticked theorem names are checked. Plans are not
    included: they cite Python function names that look like theorem names. -/
def docFiles : List String := ["README.md", "docs/COMPLETENESS.md", "docs/PROOFS.md"]

/-- Namespaces tried, in order, when a doc cites a theorem relative to the project. -/
def docNamespaces : List String :=
  ["", "LeanS7CommPlus."]

/-- A backticked token that looks like a theorem name: dotted identifier whose last
    component starts with a lowercase letter and contains an underscore
    (`decodeEndUpload_contract`, `TPKT.decode_encode`). Constants such as `DATE_AND_TIME`
    and file names do not match. -/
def looksLikeTheorem (token : String) : Bool :=
  let allowed := token.all fun c => c.isAlphanum || c == '_' || c == '.'
  match (token.splitOn ".").getLast? with
  | some last =>
    allowed && !last.isEmpty && last.front.isLower && (last.splitOn "_").length > 1 &&
      (token.splitOn ".").all (· != "")
  | none => false

/-- Backticked tokens (odd positions of a split on the backtick), whitespace-free. -/
def backtickedTokens (text : String) : List String :=
  let pieces := text.splitOn "`"
  (pieces.zipIdx.filter (fun (_, index) => index % 2 == 1)).map (·.1)
    |>.filter (fun token => !token.isEmpty && !token.any Char.isWhitespace)

def resolveTheorem (env : Environment) (token : String) : Option Name :=
  docNamespaces.findSome? fun prefix_ =>
    let name := (prefix_ ++ token).toName
    match env.find? name with
    | some (.thmInfo _) => some name
    | _ => none

def isProjectModule (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx => (env.header.moduleNames[idx.toNat]!).getRoot == `LeanS7CommPlus
  | none => false

/-- Modules whose codecs the coverage check skips: the CLI parses its own arguments, not
    controller bytes. -/
def coverageExemptModules : List Name := [`LeanS7CommPlus.Cli]

/-- The file listing the codecs that no theorem states anything about yet, each as a
    backticked name starting with `LeanS7CommPlus.` inside its `codecSection`; other
    backticked text there is prose. -/
def coverageFile : String := "docs/COVERAGE.md"
def codecSection : String := "## Codecs without a theorem"

/-- A codec for the coverage check: a project definition whose name starts with `decode`,
    `encode` or `parse`. -/
def isCodecName (n : Name) : Bool :=
  match n with
  | .str _ last => last.startsWith "decode" || last.startsWith "encode" || last.startsWith "parse"
  | _ => false

/-- The backticked names in the section of `text` that starts with `heading`, up to the
    next second-level heading. -/
def sectionNames (text heading : String) : List String :=
  match text.splitOn heading with
  | _ :: rest :: _ =>
    let body := (rest.splitOn "\n## ").headD ""
    backtickedTokens body
  | _ => []

/-- Every codec must appear in the statement of some project theorem, or be listed in
    `docs/COVERAGE.md`; a listed codec that a theorem now covers must leave the list, so
    the list only shrinks. Returns the failures and the covered and total counts. -/
def coverageCheck (env : Environment) : IO (Nat × Nat × Nat) := do
  let mut stated : NameSet := {}
  for (name, info) in env.constants.toList do
    if let .thmInfo thm := info then
      if isProjectModule env name then
        for c in thm.type.getUsedConstants do
          stated := stated.insert c
  let listed := (sectionNames (← IO.FS.readFile coverageFile) codecSection).filter
    (·.startsWith "LeanS7CommPlus.") |>.map String.toName
  let mut failures := 0
  let mut total := 0
  let mut covered := 0
  for (name, info) in env.constants.toList do
    if let .defnInfo _ := info then
      let exempt := match env.getModuleIdxFor? name with
        | some idx => coverageExemptModules.contains env.header.moduleNames[idx.toNat]!
        | none => true
      if isProjectModule env name && !exempt && !name.isInternalDetail && isCodecName name then
        total := total + 1
        if stated.contains name then
          covered := covered + 1
          if listed.contains name then
            IO.eprintln s!"{coverageFile}: `{name}` is stated in a theorem now; remove it from the list"
            failures := failures + 1
        else unless listed.contains name do
          IO.eprintln s!"codec `{name}` appears in no theorem; prove one or list it in {coverageFile}"
          failures := failures + 1
  for name in listed do
    match env.find? name with
    | some (.defnInfo _) => pure ()
    | _ =>
      IO.eprintln s!"{coverageFile}: `{name}` is not a definition"
      failures := failures + 1
  return (failures, covered, total)

unsafe def audit : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `LeanS7CommPlus }] {} 0
  let mut failures := 0
  let mut checked := 0
  for name in explicitTheorems do
    match env.find? name with
    | some (.thmInfo _) => pure ()
    | _ =>
      IO.eprintln s!"explicitly listed theorem missing (or not a theorem): {name}"
      failures := failures + 1
  let mut cited := 0
  for file in docFiles do
    let text ← IO.FS.readFile file
    for token in (backtickedTokens text).eraseDups do
      if looksLikeTheorem token then
        cited := cited + 1
        if (resolveTheorem env token).isNone then
          IO.eprintln s!"{file}: cited theorem `{token}` does not exist"
          failures := failures + 1
  for (name, info) in env.constants.toList do
    if isProjectModule env name then
      match info with
      | .thmInfo _ =>
        checked := checked + 1
        let (axioms, _) ← (collectAxioms name : CoreM (Array Name)).toIO { fileName := "<audit>", fileMap := default } { env }
        let bad := axioms.filter (fun a => !allowedAxioms.contains a)
        unless bad.isEmpty do
          IO.eprintln s!"{name} depends on disallowed axioms: {bad}"
          failures := failures + 1
      | _ => pure ()
  let (coverageFailures, covered, total) ← coverageCheck env
  failures := failures + coverageFailures
  IO.println s!"codec coverage: {covered} of {total} codecs stated in a theorem"
  IO.println s!"axiom audit: {checked} theorems checked, {cited} documented names resolved, {failures} failures"
  return if failures == 0 then 0 else 1

unsafe def main : IO UInt32 := audit
