import LeanS7CommPlus.Write

/-!
# Several items in one request, and batches over several requests

A GetMultiVariables or SetMultiVariables request carries a list of items. A batch larger
than one request may carry is split over several requests, in order, as s7commplus
`_request_chunks` splits it:

- a request holds at most `BatchLimits.maxItems` items (0: no cap; s7commplus's default
  is 50, because a CPU 1215C FW V4.2 refuses a read of 51 items);
- unless `BatchLimits.maxRequestBytes` is 0, its frame (the payload plus the framing
  overhead: 4 + 14 header bytes, the IntegrityId at 5 bytes when the session sends one,
  33 HMAC bytes in a SessionKey session, 4 trailer bytes) stays within the limit
  (s7commplus's default 900, from PLCSIM Advanced V8).

The planner is a literal port: it estimates how many items fit from the one-item
payload sizes and the fixed part the first two items share, builds the request and
drops items from its end while it is too large. A single item too large on its own is
refused before anything is sent. `planRequests_spec` proves that the requests hold the
items in order, each request non-empty and within both limits; the limits are checked
again on every planned request, so the theorem does not rest on the estimate.

`batchReadResults` and `batchWriteErrors` merge the replies to the requests into one
result per item, in request order (`readBatch_one_per_item`, `writeBatch_one_per_item`).
-/

namespace LeanS7CommPlus

open LeanS7

/-- How large one request of a batch may be, as s7commplus's `max_items_per_request` and
    `max_request_bytes`. 0 turns a limit off. -/
structure BatchLimits where
  maxItems : Nat := 50
  maxRequestBytes : Nat := 900
  deriving Repr, BEq

/-- Bytes a request frame adds to its payload (s7commplus `_request_frame_overhead`):
    the frame header and trailer, the request header, the IntegrityId at its longest when
    the session sends one, and the HMAC in a SessionKey session. -/
def requestFrameOverhead (withIntegrityId sessionKey : Bool) : Nat :=
  4 + 14 + (if withIntegrityId then 5 else 0) + (if sessionKey then 1 + 32 else 0) + 4

/-! ## Planning -/

/-- How many items the next request takes before trimming: the first, then each next one
    while the request holds fewer than `cap` items and the estimate stays within the
    budget. `estimate` is the size so far, `count` the items so far. -/
def estimateCount (cap : Nat) (budget fixed : Int) : Int → List Int → Nat → Nat
  | _, [], count => count
  | estimate, single :: more, count =>
    if count < cap ∧ estimate + single - fixed ≤ budget then
      estimateCount cap budget fixed (estimate + single - fixed) more (count + 1)
    else count

/-- Drop items from the end of a request while it does not fit and holds more than one. -/
def trimCount (fits : Nat → Bool) : Nat → Nat
  | count + 2 => if fits (count + 2) then count + 2 else trimCount fits (count + 1)
  | count => count

/-- The requests of a batch: each step takes `next remaining` items. Every request is
    checked against the item cap and, with a budget, against the payload budget. `start`
    is the number of items planned so far, for the error message. -/
def planLoop {α : Type} (cap : Nat) (budget : Option Int) (size : List α → Nat)
    (tooLarge : Nat → Nat → String) (next : List (α × Int) → Nat) :
    Nat → Nat → List (α × Int) → Except String (List (List α))
  | _, _, [] => .ok []
  | 0, _, _ :: _ => .error "request planning did not finish"
  | fuel + 1, start, entry :: rest =>
    let remaining := entry :: rest
    let count := next remaining
    let chunk := (remaining.take count).map (·.1)
    if count = 0 ∨ cap < count then .error "request planning took no item or too many"
    else match budget with
      | some limit =>
        if limit < (size chunk : Int) then .error (tooLarge start (size chunk))
        else (planLoop cap budget size tooLarge next fuel (start + count) (remaining.drop count)).map
          (chunk :: ·)
      | none => (planLoop cap budget size tooLarge next fuel (start + count) (remaining.drop count)).map
          (chunk :: ·)

/-- Split `items`, in order, into requests, as s7commplus `_request_chunks` does. `size`
    gives the payload size of a request holding the given items (without the IntegrityId,
    which `overhead` counts), and `overhead` is `requestFrameOverhead` of the session. -/
def planRequests {α : Type} (limits : BatchLimits) (overhead : Nat) (size : List α → Nat)
    (items : List α) : Except String (List (List α)) :=
  match items with
  | [] => .ok []
  | first :: rest =>
    let cap := if 0 < limits.maxItems then limits.maxItems else items.length
    if limits.maxRequestBytes = 0 then
      planLoop cap none size (fun _ _ => "") (fun remaining => min cap remaining.length)
        items.length 0 (items.map (·, 0))
    else
      let budget : Int := limits.maxRequestBytes - overhead
      let singles := items.map fun item => ((size [item] : Nat) : Int)
      let fixed : Int := match rest with
        | second :: _ => (size [first] : Int) + size [second] - size [first, second]
        | [] => 0
      let tooLarge (start bytes : Nat) :=
        s!"item {start + 1} alone needs a {bytes + overhead}-byte request, over " ++
          s!"max_request_bytes={limits.maxRequestBytes}; split the value or raise max_request_bytes"
      let next (remaining : List (α × Int)) : Nat :=
        match remaining with
        | [] => 0
        | (_, single) :: more =>
          trimCount (fun count => (size ((remaining.take count).map (·.1)) : Int) ≤ budget)
            (estimateCount cap budget fixed single (more.map (·.2)) 1)
      planLoop cap (some budget) size tooLarge next items.length 0 (items.zip singles)

theorem planLoop_spec {α : Type} (cap : Nat) (budget : Option Int) (size : List α → Nat)
    (tooLarge : Nat → Nat → String) (next : List (α × Int) → Nat) (fuel start : Nat)
    (remaining : List (α × Int)) (chunks : List (List α))
    (h : planLoop cap budget size tooLarge next fuel start remaining = .ok chunks) :
    chunks.flatten = remaining.map (·.1) ∧
      ∀ chunk ∈ chunks, chunk ≠ [] ∧ chunk.length ≤ cap ∧
        ∀ limit, budget = some limit → (size chunk : Int) ≤ limit := by
  induction fuel generalizing start remaining chunks with
  | zero =>
    cases remaining with
    | nil => simp [planLoop] at h; subst h; simp
    | cons _ _ => simp [planLoop] at h
  | succ fuel ih =>
    cases remaining with
    | nil => simp [planLoop] at h; subst h; simp
    | cons entry rest =>
      simp only [planLoop] at h
      split at h
      · contradiction
      · rename_i hcount
        simp only [not_or, Nat.not_lt] at hcount
        obtain ⟨hpos, hcap⟩ := hcount
        have hchunk : ((entry :: rest).take (next (entry :: rest))).map (·.1) ≠ [] := by
          cases hn : next (entry :: rest) with
          | zero => exact absurd hn hpos
          | succ n => simp
        have hlen : (((entry :: rest).take (next (entry :: rest))).map (·.1)).length ≤ cap := by
          simp only [List.length_map, List.length_take]
          omega
        have finish : ∀ (more : List (List α)),
            planLoop cap budget size tooLarge next fuel (start + next (entry :: rest))
              ((entry :: rest).drop (next (entry :: rest))) = .ok more →
            (∀ limit, budget = some limit →
              (size (((entry :: rest).take (next (entry :: rest))).map (·.1)) : Int) ≤ limit) →
            (((entry :: rest).take (next (entry :: rest))).map (·.1) :: more).flatten =
                (entry :: rest).map (·.1) ∧
              ∀ chunk ∈ ((entry :: rest).take (next (entry :: rest))).map (·.1) :: more,
                chunk ≠ [] ∧ chunk.length ≤ cap ∧
                  ∀ limit, budget = some limit → (size chunk : Int) ≤ limit := by
          intro more hmore hfit
          obtain ⟨hflat, hall⟩ := ih _ _ _ hmore
          refine ⟨?_, ?_⟩
          · rw [List.flatten_cons, hflat, ← List.map_append, List.take_append_drop]
          · intro chunk hmem
            simp only [List.mem_cons] at hmem
            rcases hmem with rfl | hmem
            · exact ⟨hchunk, hlen, hfit⟩
            · exact hall chunk hmem
        cases budget with
        | some limit =>
          simp only at h
          split at h
          · contradiction
          · cases hmore : planLoop cap (some limit) size tooLarge next fuel
                (start + next (entry :: rest)) ((entry :: rest).drop (next (entry :: rest))) with
            | error e => simp [hmore, Except.map] at h
            | ok more =>
              simp only [hmore, Except.map, Except.ok.injEq] at h
              subst h
              apply finish more hmore
              intro limit' hl
              cases hl
              omega
        | none =>
          simp only at h
          cases hmore : planLoop cap none size tooLarge next fuel
              (start + next (entry :: rest)) ((entry :: rest).drop (next (entry :: rest))) with
          | error e => simp [hmore, Except.map] at h
          | ok more =>
            simp only [hmore, Except.map, Except.ok.injEq] at h
            subst h
            apply finish more hmore
            intro limit' hl
            cases hl

/-- The planned requests hold the items in order, none is empty, each holds at most
    `maxItems` items when that limit is on, and each request frame stays within
    `maxRequestBytes` when that limit is on. -/
theorem planRequests_spec {α : Type} (limits : BatchLimits) (overhead : Nat)
    (size : List α → Nat) (items : List α) (chunks : List (List α))
    (h : planRequests limits overhead size items = .ok chunks) :
    chunks.flatten = items ∧
      ∀ chunk ∈ chunks, chunk ≠ [] ∧
        (0 < limits.maxItems → chunk.length ≤ limits.maxItems) ∧
        (0 < limits.maxRequestBytes → size chunk + overhead ≤ limits.maxRequestBytes) := by
  unfold planRequests at h
  cases items with
  | nil => simp at h; subst h; simp
  | cons first rest =>
    simp only at h
    split at h
    · rename_i hzero
      obtain ⟨hflat, hall⟩ := planLoop_spec _ _ _ _ _ _ _ _ _ h
      refine ⟨by simpa [Function.comp_def] using hflat, fun chunk hmem => ?_⟩
      obtain ⟨hne, hcap, -⟩ := hall chunk hmem
      refine ⟨hne, fun hpos => ?_, fun hpos => by omega⟩
      simpa [hpos] using hcap
    · rename_i hbytes
      obtain ⟨hflat, hall⟩ := planLoop_spec _ _ _ _ _ _ _ _ _ h
      refine ⟨?_, fun chunk hmem => ?_⟩
      · rw [hflat]
        exact List.map_fst_zip (by simp)
      · obtain ⟨hne, hcap, hfit⟩ := hall chunk hmem
        refine ⟨hne, fun hpos => by simpa [hpos] using hcap, fun _ => ?_⟩
        have := hfit _ rfl
        omega

/-! ## Merging the replies -/

/-- The parts of a batch, one per request, concatenated in order. -/
def mergeParts {γ β : Type} (part : γ → Except DecodeError (List β)) :
    List γ → Except DecodeError (List β)
  | [] => .ok []
  | entry :: rest => do
    let first ← part entry
    let more ← mergeParts part rest
    pure (first ++ more)

theorem mergeParts_spec {γ β : Type} (part : γ → Except DecodeError (List β)) (entries : List γ)
    (results : List β) (h : mergeParts part entries = .ok results) :
    ∃ parts : List (List β), results = parts.flatten ∧ parts.length = entries.length ∧
      ∀ i (hi : i < entries.length) (hj : i < parts.length), part entries[i] = .ok parts[i] := by
  induction entries generalizing results with
  | nil => simp [mergeParts] at h; subst h; exact ⟨[], by simp, by simp, fun i hi => by simp at hi⟩
  | cons entry rest ih =>
    simp only [mergeParts, bind, Except.bind] at h
    split at h
    · contradiction
    · rename_i first hfirst
      split at h
      · contradiction
      · rename_i more hmore
        simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        obtain ⟨parts, hflat, hlen, hall⟩ := ih more hmore
        refine ⟨first :: parts, by simp [hflat], by simp [hlen], fun i hi hj => ?_⟩
        cases i with
        | zero => simpa using hfirst
        | succ i => simpa using hall i (by simp at hi; omega) (by simp at hj; omega)

/-- Merged parts of the given lengths hold as many results as the lengths add up to. -/
theorem mergeParts_length {γ β : Type} (part : γ → Except DecodeError (List β))
    (count : γ → Nat) (hcount : ∀ entry result, part entry = .ok result → result.length = count entry)
    (entries : List γ) (results : List β) (h : mergeParts part entries = .ok results) :
    results.length = (entries.map count).sum := by
  induction entries generalizing results with
  | nil => simp [mergeParts] at h; subst h; simp
  | cons entry rest ih =>
    simp only [mergeParts, bind, Except.bind] at h
    split at h
    · contradiction
    · rename_i first hfirst
      split at h
      · contradiction
      · rename_i more hmore
        simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        simp [hcount _ _ hfirst, ih more hmore]

/-- A reply with a non-zero return value and no failed item: the request was refused as
    a whole, as s7commplus `_parse_read_response` reads it, even when values follow. With
    failed items the return value only says that some failed (gijzelaerr/s7commplus-python#129). -/
def ReadReply.refused (reply : ReadReply) : Bool :=
  reply.returnValue != 0 && reply.errors.isEmpty

/-- One result per item of a GetMultiVariables reply for `count` items. A request
    refused as a whole gives every item the return value as its error, where s7commplus
    `_db_read_values` gives every item `b""`; any other reply goes through
    `ReadReply.results`. -/
def ReadReply.itemResults (reply : ReadReply) (count : Nat) : Except DecodeError (List ItemResult) :=
  if reply.refused then .ok (List.replicate count (.error reply.returnValue))
  else reply.results count

/-- One result per item, each sound: a refusal's return value, or as in
    `ReadReply.results_spec`. -/
theorem ReadReply.itemResults_spec (reply : ReadReply) (count : Nat) (results : List ItemResult)
    (h : reply.itemResults count = .ok results) :
    results.length = count ∧
      ((reply.refused = true ∧ ∀ result ∈ results, result = .error reply.returnValue) ∨
        (reply.refused = false ∧ reply.results count = .ok results)) := by
  unfold ReadReply.itemResults at h
  split at h
  · rename_i hrefused
    simp only [Except.ok.injEq] at h
    subst h
    exact ⟨by simp, .inl ⟨hrefused, fun result hmem => (List.mem_replicate.mp hmem).2⟩⟩
  · rename_i hrefused
    exact ⟨(reply.results_spec count results h).1, .inr ⟨by simpa using hrefused, h⟩⟩

/-- The results of a batch read: the replies to its requests, each with the number of
    items its request held, merged in order. -/
def batchReadResults (replies : List (Nat × ReadReply)) : Except DecodeError (List ItemResult) :=
  mergeParts (fun (count, reply) => reply.itemResults count) replies

/-- A batch read gives one result per requested item, in request order: the planned
    requests hold the items in order (`planRequests_spec`), and the results are the
    replies' per-item results (`ReadReply.itemResults_spec`), one part per request in
    the order the requests were sent, each as long as its request. -/
theorem readBatch_one_per_item {α : Type} (limits : BatchLimits) (overhead : Nat)
    (size : List α → Nat) (items : List α) (chunks : List (List α)) (replies : List ReadReply)
    (results : List ItemResult)
    (hplan : planRequests limits overhead size items = .ok chunks)
    (hreplies : replies.length = chunks.length)
    (h : batchReadResults ((chunks.map List.length).zip replies) = .ok results) :
    results.length = items.length ∧
      ∃ parts : List (List ItemResult), results = parts.flatten ∧
        parts.length = chunks.length ∧
        ∀ i (hi : i < chunks.length) (hr : i < replies.length) (hp : i < parts.length),
          replies[i].itemResults chunks[i].length = .ok parts[i] := by
  unfold batchReadResults at h
  have hlen := mergeParts_length (fun (entry : Nat × ReadReply) => entry.2.itemResults entry.1)
    (fun entry => entry.1) (fun entry result hr => (ReadReply.itemResults_spec _ _ _ hr).1) _ _ h
  obtain ⟨parts, hflat, hplen, hall⟩ := mergeParts_spec _ _ _ h
  have hzip : ((chunks.map List.length).zip replies).length = chunks.length := by simp [hreplies]
  refine ⟨?_, parts, hflat, by rw [hplen, hzip], fun i hi hr hp => ?_⟩
  · rw [hlen, List.map_fst_zip (by simp [hreplies])]
    rw [← (planRequests_spec limits overhead size items chunks hplan).1, List.length_flatten]
  · have := hall i (by rw [hzip]; exact hi) hp
    simpa using this

/-! ## Write results -/

/-- SERVICE_EXECUTED_WITH_PARTIAL_ERROR: source byte 0 and code 19 in the low 16 bits
    (s7commplus `ReturnValue.from_int`). An S7-1500 answers a write that refuses some
    items with it and lists the refused items (s7commplus#193). -/
def partialError (returnValue : UInt64) : Bool :=
  (returnValue >>> 32) &&& 0xff == 0 && returnValue &&& 0xffff == 19

/-- Item numbers are distinct and all within `1..count`. -/
def WriteReply.WellNumbered (reply : WriteReply) (count : Nat) : Prop :=
  (reply.errors.map (·.1)).Nodup ∧ ∀ entry ∈ reply.errors, 1 ≤ entry.1.toNat ∧ entry.1.toNat ≤ count

instance (reply : WriteReply) (count : Nat) : Decidable (reply.WellNumbered count) := by
  unfold WriteReply.WellNumbered; infer_instance

/-- Whether a SetMultiVariables reply answers item by item: a zero return value, or a
    partial error with a non-empty item list. Any other reply refuses the request as a
    whole (s7commplus `_write_errors_or_refusal`). -/
def WriteReply.perItem (reply : WriteReply) : Bool :=
  reply.returnValue == 0 || (partialError reply.returnValue && !reply.errors.isEmpty)

/-- The PLC error of each of `count` written items, `none` for an item it accepted. A
    request refused as a whole refuses each item with its return value, as s7commplus
    `_write_item_errors` does; an item list that names an item twice or outside the
    request is refused. -/
def WriteReply.itemErrors (reply : WriteReply) (count : Nat) :
    Except DecodeError (List (Option UInt64)) :=
  if reply.perItem then
    if reply.WellNumbered count then
      .ok ((List.range count).map fun index =>
        (reply.errors.find? (·.1 == UInt32.ofNat (index + 1))).map (·.2))
    else .error (.invalidField 0 "write reply names an item twice or outside the request")
  else .ok (List.replicate count (some reply.returnValue))

/-- One entry per written item: when the reply answers item by item, an error is that
    item's entry in the error list and `none` means the list does not name the item; a
    refused request refuses every item with its return value. -/
theorem WriteReply.itemErrors_spec (reply : WriteReply) (count : Nat)
    (results : List (Option UInt64)) (h : reply.itemErrors count = .ok results) :
    results.length = count ∧ ∀ i (hi : i < results.length),
      (reply.perItem = true →
        (∀ error, results[i] = some error → (UInt32.ofNat (i + 1), error) ∈ reply.errors) ∧
        (results[i] = none → ∀ entry ∈ reply.errors, entry.1 ≠ UInt32.ofNat (i + 1))) ∧
      (reply.perItem = false → results[i] = some reply.returnValue) := by
  unfold WriteReply.itemErrors at h
  split at h
  · rename_i hper
    split at h
    · simp only [Except.ok.injEq] at h
      subst h
      refine ⟨by simp, fun i hi => ⟨fun _ => ⟨fun error he => ?_, fun he => ?_⟩, fun hf => ?_⟩⟩
      · simp only [List.getElem_map, List.getElem_range, Option.map_eq_some_iff] at he
        obtain ⟨entry, hfind, rfl⟩ := he
        have hmem := List.mem_of_find?_eq_some hfind
        have heq := List.find?_some hfind
        simp only [beq_iff_eq] at heq
        rw [← heq]
        exact hmem
      · simp only [List.getElem_map, List.getElem_range, Option.map_eq_none_iff,
          List.find?_eq_none, beq_iff_eq] at he
        intro entry hmem hentry
        exact he entry hmem hentry
      · simp [hper] at hf
    · contradiction
  · rename_i hper
    simp only [Except.ok.injEq] at h
    subst h
    refine ⟨by simp, fun i hi => ⟨fun ht => by simp [ht] at hper, fun _ => by simp⟩⟩

/-- The errors of a batch write: the replies to its requests, each with the number of
    items its request held, merged in order. -/
def batchWriteErrors (replies : List (Nat × WriteReply)) :
    Except DecodeError (List (Option UInt64)) :=
  mergeParts (fun (count, reply) => reply.itemErrors count) replies

/-- A batch write gives one entry per written item, in request order. -/
theorem writeBatch_one_per_item {α : Type} (limits : BatchLimits) (overhead : Nat)
    (size : List α → Nat) (items : List α) (chunks : List (List α)) (replies : List WriteReply)
    (results : List (Option UInt64))
    (hplan : planRequests limits overhead size items = .ok chunks)
    (hreplies : replies.length = chunks.length)
    (h : batchWriteErrors ((chunks.map List.length).zip replies) = .ok results) :
    results.length = items.length ∧
      ∃ parts : List (List (Option UInt64)), results = parts.flatten ∧
        parts.length = chunks.length ∧
        ∀ i (hi : i < chunks.length) (hr : i < replies.length) (hp : i < parts.length),
          replies[i].itemErrors chunks[i].length = .ok parts[i] := by
  unfold batchWriteErrors at h
  have hlen := mergeParts_length (fun (entry : Nat × WriteReply) => entry.2.itemErrors entry.1)
    (fun entry => entry.1) (fun entry result hr => (WriteReply.itemErrors_spec _ _ _ hr).1) _ _ h
  obtain ⟨parts, hflat, hplen, hall⟩ := mergeParts_spec _ _ _ h
  have hzip : ((chunks.map List.length).zip replies).length = chunks.length := by simp [hreplies]
  refine ⟨?_, parts, hflat, by rw [hplen, hzip], fun i hi hr hp => ?_⟩
  · rw [hlen, List.map_fst_zip (by simp [hreplies])]
    rw [← (planRequests_spec limits overhead size items chunks hplan).1, List.length_flatten]
  · have := hall i (by rw [hzip]; exact hi) hp
    simpa using this

end LeanS7CommPlus
