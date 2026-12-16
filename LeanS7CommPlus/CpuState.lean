import LeanS7CommPlus.Tree

/-!
# CPU operating state

The operating state a CPU reports in the reply to an EXPLORE of its CPU execution unit
(`theCPUexecUnit`, relation id 52), read from the object tree as s7commplus
`client._parse_cpu_state` reads it from the bytes:

- the DINT member OperatingState (0xD9E) of the struct attribute 0x8BD whose struct id is
  0xD99 decides whenever the reply carries one: 8 is RUN and 4 is STOP (PLCSIM Advanced,
  CPU 1511 FW V2.9, `tests/fixtures/plcsim_cpu_exec_unit_20261008.py` in s7commplus), any
  other code, or two different codes, give UNKNOWN;
- without it the UINT attributes 0x1F80 and 0x1F81 decide: 1 and 7 are RUN and 0 and 0
  STOP, seen on hardware; anything else, including an absent attribute or two different
  values, is UNKNOWN.

Which codes mean RUN and STOP is controller evidence, not a theorem: it is recorded as the
named parameters below with the captures that fix them. The theorems say that the
decision is the one these rules describe: `cpuState_run_iff` and `cpuState_stop_iff`.

The reference scans the bytes for the attribute tags, so it reads them anywhere, also inside
opaque data, and it takes a UINT or the DINT with flags 0x00 or 0x80 (only 0x00 before
gijzelaerr/s7commplus-python#307). Here they are read from the
decoded tree: at any depth, as attributes, and with either scalar flags byte `decodeValue`
accepts, 0x00 or the 0x80 a CPU 1512SP F-1 PN FW V1.8.4 sets on every value (`decodePValue`),
and a reply without the execution unit object is refused (`readCpuState`).
-/

namespace LeanS7CommPlus

/-- The relation id of the CPU execution unit (s7commplus `Ids.NATIVE_THE_CPU_EXEC_UNIT_RID`). -/
def cpuExecUnitId : UInt32 := 52

/-- The struct attribute holding the operating state and its struct id (s7commplus
    `Ids.CPU_EXEC_UNIT_OPERATING_STATE_STRUCT`, `…_STRUCT_ID`). -/
def operatingStateAttribute : UInt32 := 0x8BD
def operatingStateStructId : UInt32 := 0xD99

/-- The DINT member with the state code (s7commplus `Ids.CPU_EXEC_UNIT_OPERATING_STATE`). -/
def operatingStateMember : UInt32 := 0xD9E

/-- The cycle-load attributes (s7commplus `Ids.CPU_EXEC_UNIT_EXECUTING`, `…_OPERATING_MODE`). -/
def executingAttribute : UInt32 := 0x1F80
def operatingModeAttribute : UInt32 := 0x1F81

/-- The state codes PLCSIM Advanced (CPU 1511 FW V2.9) reports in RUN and STOP (s7commplus
    `OPERATING_STATE_RUN_OBSERVED`, `OPERATING_STATE_STOP_OBSERVED`). -/
def operatingStateRun : Int32 := 8
def operatingStateStop : Int32 := 4

inductive CpuState where
  | run
  | stop
  | unknown
  deriving BEq, DecidableEq, Repr

def CpuState.name : CpuState → String
  | .run => "RUN"
  | .stop => "STOP"
  | .unknown => "UNKNOWN"

/-- The state codes of the tree: for each operating-state struct, the code of its first
    direct member 0xD9E when that member is a scalar DINT. A struct whose first member
    0xD9E has another type gives no code, as in the reference. -/
def stateCodes (items : List Item) : List Int32 :=
  go [] items
where
  /-- `frames` holds, for each open struct, whether it is an operating-state struct whose
      member 0xD9E has not been seen yet. -/
  go : List Bool → List Item → List Int32
    | _, [] => []
    | frames, .attributeStruct id structId :: rest =>
      go ((id == operatingStateAttribute && structId == operatingStateStructId) :: frames) rest
    | frames, .memberStruct _ _ :: rest => go (false :: frames) rest
    | _ :: frames, .structEnd :: rest => go frames rest
    | true :: frames, .member key value :: rest =>
      if key == operatingStateMember then
        match value with
        | .scalar (.dint code) => code :: go (false :: frames) rest
        | _ => go (false :: frames) rest
      else go (true :: frames) rest
    | frames, _ :: rest => go frames rest

/-- The values of the scalar UINT attributes with this id, anywhere in the tree. -/
def uintAttributes (id : UInt32) : List Item → List UInt16
  | [] => []
  | .attribute key (.scalar (.uint value)) :: rest =>
    if key == id then value :: uintAttributes id rest else uintAttributes id rest
  | _ :: rest => uintAttributes id rest

/-- Every element of the list is `value`, and there is one. -/
def allEqual {α : Type} [BEq α] (values : List α) (value : α) : Bool :=
  !values.isEmpty && values.all (· == value)

def cpuState (items : List Item) : CpuState :=
  let codes := stateCodes items
  if !codes.isEmpty then
    if allEqual codes operatingStateRun then .run
    else if allEqual codes operatingStateStop then .stop
    else .unknown
  else
    let executing := uintAttributes executingAttribute items
    let mode := uintAttributes operatingModeAttribute items
    if allEqual executing 1 && allEqual mode 7 then .run
    else if allEqual executing 0 && allEqual mode 0 then .stop
    else .unknown

/-- Whether the tree holds an object with this relation id. -/
def hasObject (relationId : UInt32) : List Item → Bool
  | [] => false
  | .objectStart id .. :: rest => id == relationId || hasObject relationId rest
  | _ :: rest => hasObject relationId rest

/-- The state of a reply that holds the CPU execution unit. A reply without it, such as one
    whose objects do not start where the header says they do, is refused rather than read
    as UNKNOWN; the reference scans whatever bytes it gets. -/
def readCpuState (items : List Item) : Except String CpuState :=
  if hasObject cpuExecUnitId items then .ok (cpuState items)
  else .error "EXPLORE reply holds no CPU execution unit"

theorem allEqual_iff {α : Type} [BEq α] [LawfulBEq α] (values : List α) (value : α) :
    allEqual values value = true ↔ values ≠ [] ∧ ∀ x ∈ values, x = value := by
  cases values <;> simp [allEqual, List.all_eq_true]

/-- RUN exactly when the reply has state codes and all are 8, or has none and the
    cycle-load attributes are all 1 and all 7. -/
theorem cpuState_run_iff (items : List Item) :
    cpuState items = .run ↔
      (stateCodes items ≠ [] ∧ ∀ code ∈ stateCodes items, code = operatingStateRun) ∨
      (stateCodes items = [] ∧
        uintAttributes executingAttribute items ≠ [] ∧
        (∀ v ∈ uintAttributes executingAttribute items, v = 1) ∧
        uintAttributes operatingModeAttribute items ≠ [] ∧
        (∀ v ∈ uintAttributes operatingModeAttribute items, v = 7)) := by
  unfold cpuState
  simp only
  by_cases hc : stateCodes items = []
  · rw [if_neg (by simp [hc])]
    by_cases hr : (allEqual (uintAttributes executingAttribute items) 1 &&
        allEqual (uintAttributes operatingModeAttribute items) 7) = true
    · rw [if_pos hr]
      simp only [Bool.and_eq_true, allEqual_iff] at hr
      exact ⟨fun _ => Or.inr ⟨hc, hr.1.1, hr.1.2, hr.2.1, hr.2.2⟩, fun _ => rfl⟩
    · rw [if_neg hr]
      constructor
      · intro h
        split at h <;> cases h
      · rintro (⟨h, -⟩ | ⟨-, h1, h2, h3, h4⟩)
        · exact absurd hc h
        · exact absurd (by simp only [Bool.and_eq_true, allEqual_iff]; exact ⟨⟨h1, h2⟩, h3, h4⟩) hr
  · rw [if_pos (by cases h : stateCodes items <;> simp_all)]
    by_cases hr : allEqual (stateCodes items) operatingStateRun = true
    · rw [if_pos hr]
      rw [allEqual_iff] at hr
      exact ⟨fun _ => Or.inl hr, fun _ => rfl⟩
    · rw [if_neg hr]
      constructor
      · intro h
        split at h <;> cases h
      · rintro (h | ⟨h, -⟩)
        · exact absurd ((allEqual_iff _ _).2 h) hr
        · exact absurd h hc

/-- STOP exactly when the reply has state codes and all are 4, or has none and the
    cycle-load attributes are all 0. -/
theorem cpuState_stop_iff (items : List Item) :
    cpuState items = .stop ↔
      (stateCodes items ≠ [] ∧ ∀ code ∈ stateCodes items, code = operatingStateStop) ∨
      (stateCodes items = [] ∧
        uintAttributes executingAttribute items ≠ [] ∧
        (∀ v ∈ uintAttributes executingAttribute items, v = 0) ∧
        uintAttributes operatingModeAttribute items ≠ [] ∧
        (∀ v ∈ uintAttributes operatingModeAttribute items, v = 0)) := by
  unfold cpuState
  simp only
  by_cases hc : stateCodes items = []
  · rw [if_neg (by simp [hc])]
    by_cases hr : (allEqual (uintAttributes executingAttribute items) 1 &&
        allEqual (uintAttributes operatingModeAttribute items) 7) = true
    · rw [if_pos hr]
      simp only [Bool.and_eq_true, allEqual_iff] at hr
      refine ⟨(fun h => by cases h), ?_⟩
      rintro (⟨h, -⟩ | ⟨-, h1, h2, -, -⟩)
      · exact absurd hc h
      · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ h1
        have h1x := hr.1.2 x hx
        rw [h2 x hx] at h1x
        exact absurd h1x (by decide)
    · rw [if_neg hr]
      by_cases hs : (allEqual (uintAttributes executingAttribute items) 0 &&
          allEqual (uintAttributes operatingModeAttribute items) 0) = true
      · rw [if_pos hs]
        simp only [Bool.and_eq_true, allEqual_iff] at hs
        exact ⟨fun _ => Or.inr ⟨hc, hs.1.1, hs.1.2, hs.2.1, hs.2.2⟩, fun _ => rfl⟩
      · rw [if_neg hs]
        refine ⟨(fun h => by cases h), ?_⟩
        rintro (⟨h, -⟩ | ⟨-, h1, h2, h3, h4⟩)
        · exact absurd hc h
        · exact absurd (by simp only [Bool.and_eq_true, allEqual_iff]; exact ⟨⟨h1, h2⟩, h3, h4⟩) hs
  · rw [if_pos (by cases h : stateCodes items <;> simp_all)]
    by_cases hr : allEqual (stateCodes items) operatingStateRun = true
    · rw [if_pos hr]
      rw [allEqual_iff] at hr
      refine ⟨(fun h => by cases h), ?_⟩
      rintro (⟨h1, h2⟩ | ⟨h, -⟩)
      · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ h1
        have h1x := hr.2 x hx
        rw [h2 x hx] at h1x
        exact absurd h1x (by decide)
      · exact absurd h hc
    · rw [if_neg hr]
      by_cases hs : allEqual (stateCodes items) operatingStateStop = true
      · rw [if_pos hs]
        rw [allEqual_iff] at hs
        exact ⟨fun _ => Or.inl hs, fun _ => rfl⟩
      · rw [if_neg hs]
        refine ⟨(fun h => by cases h), ?_⟩
        rintro (h | ⟨h, -⟩)
        · exact absurd ((allEqual_iff _ _).2 h) hs
        · exact absurd h hc

end LeanS7CommPlus
