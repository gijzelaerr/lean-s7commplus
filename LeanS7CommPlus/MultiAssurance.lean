import LeanS7CommPlus.Multi

/-!
# The batch loops, proved

`readBatchWith` and `writeBatchWith` run in any monad that can throw an `IO.Error`. The
clients run them in `IO`; here they run in `Trace`, a pure monad that logs every request
sent and keeps the log when an error is thrown, with an exchange (`recorded`) that logs
the request and answers it with a given function. The theorems say what the loops send
and return:

- `readBatchWith_recorded`, `writeBatchWith_recorded`: the requests sent are exactly the
  planned ones (`planReads`, `planWrites`), each once and in order, and the result is the
  merge of their replies;
- `readBatchWith_plan_error`, `writeBatchWith_plan_error`: a batch the planner refuses
  (an item too large for any request) sends nothing;
- `writeEach_stops`: a write stops at the first reply that refuses its request as a
  whole, so no request after it is sent;
- `readBatchWith_one_per_item`, `writeBatchWith_one_per_item`: a batch that succeeds
  gives one result per item, connecting the loops to `readBatch_one_per_item` and
  `writeBatch_one_per_item`.

The exchange itself (framing, sealing, decoding the reply) is the client's and is not
modelled here.
-/

namespace LeanS7CommPlus

/-- The trace monad of the batch theorems: errors as `IO.Error`, over a log of the
    requests sent that an error does not erase. -/
abbrev Trace (ρ : Type) := ExceptT IO.Error (StateM (List ρ))

/-- An exchange that logs the request and answers it with `respond`. -/
def recorded {ρ β : Type} (respond : ρ → β) : Unit → ρ → Trace ρ (Unit × β) :=
  fun _ request => ExceptT.mk fun sent => (.ok ((), respond request), sent ++ [request])

theorem readEach_recorded (respond : ReadRequest → ReadReply) :
    ∀ (requests sent : List ReadRequest),
      (readEach (recorded respond) () requests).run.run sent =
        (.ok ((), requests.map fun r => (r.addresses.length, respond r)), sent ++ requests)
  | [], sent => by simp [readEach]; rfl
  | request :: rest, sent => by
    have ih := readEach_recorded respond rest (sent ++ [request])
    simp only [readEach, ExceptT.run_bind]
    show (StateT.run _ sent) = _
    simp only [StateT.run] at ih
    simp [recorded, ExceptT.run_mk, StateT.run, bind, StateT.bind, ih]
    rfl

/-- With a recorded exchange, a batch read sends exactly the planned requests, each once
    and in order, and returns the merge of their replies. -/
theorem readBatchWith_recorded (respond : ReadRequest → ReadReply) (limits : BatchLimits)
    (overhead : Nat) (form : QualifierForm) (addresses : List ItemAddress) (requests : List ReadRequest)
    (h : planReads limits overhead form addresses = .ok requests) :
    (readBatchWith () (recorded respond) limits overhead form addresses).run.run [] =
      ((match batchReadResults (requests.map fun r => (r.addresses.length, respond r)) with
        | .ok results => .ok ((), results)
        | .error e => .error (IO.userError s!"read results: {reprStr e}")), requests) := by
  have he := readEach_recorded respond requests []
  simp only [StateT.run] at he
  simp only [readBatchWith, planOrThrow, h, ExceptT.run_bind]
  simp only [ExceptT.run] at he
  cases hb : batchReadResults (requests.map fun r => (r.addresses.length, respond r)) <;>
    simp [ExceptT.pure, ExceptT.run, ExceptT.mk, StateT.run, StateT.bind, StateT.pure, bind, pure, he, hb,
      orThrow, throw, throwThe, MonadExceptOf.throw] <;> rfl

/-- A batch read whose plan fails sends nothing. -/
theorem readBatchWith_plan_error (respond : ReadRequest → ReadReply) (limits : BatchLimits)
    (overhead : Nat) (form : QualifierForm) (addresses : List ItemAddress) (message : String)
    (h : planReads limits overhead form addresses = .error message) :
    (readBatchWith () (recorded respond) limits overhead form addresses).run.run [] =
      (.error (IO.userError message), []) := by
  simp only [readBatchWith, planOrThrow, h]
  rfl

/-- A batch read that succeeds sent exactly the planned requests, in order, and gives one
    result per address (`readBatch_one_per_item` through the real exchange loop). -/
theorem readBatchWith_one_per_item (respond : ReadRequest → ReadReply) (limits : BatchLimits)
    (overhead : Nat) (form : QualifierForm) (addresses : List ItemAddress)
    (results : List ItemResult) (sent : List ReadRequest)
    (h : (readBatchWith () (recorded respond) limits overhead form addresses).run.run [] =
      (.ok ((), results), sent)) :
    planReads limits overhead form addresses = .ok sent ∧ results.length = addresses.length := by
  cases hplan : planReads limits overhead form addresses with
  | error message =>
    rw [readBatchWith_plan_error respond limits overhead form addresses message hplan] at h
    have h1 := congrArg Prod.fst h
    cases h1
  | ok requests =>
    rw [readBatchWith_recorded respond limits overhead form addresses requests hplan] at h
    cases hb : batchReadResults (requests.map fun r => (r.addresses.length, respond r)) with
    | error e =>
      simp only [hb] at h
      have h1 := congrArg Prod.fst h
      cases h1
    | ok merged =>
      simp only [hb] at h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h1 h2
      subst h2
      obtain ⟨-, rfl⟩ := h1
      refine ⟨rfl, ?_⟩
      simp only [planReads, Except.map] at hplan
      split at hplan
      · contradiction
      · rename_i chunks hchunks
        simp only [Except.ok.injEq] at hplan
        subst hplan
        have hzip : ∀ cs : List (List ItemAddress),
            ((cs.map fun chunk => ({ addresses := chunk, form, keyQualifier := 0 } : ReadRequest)).map
              fun r => (r.addresses.length, respond r)) =
            (cs.map List.length).zip (cs.map fun chunk => respond { addresses := chunk, form, keyQualifier := 0 }) := by
          intro cs
          induction cs with
          | nil => rfl
          | cons c cs ih => simp only [List.map_cons, List.zip_cons_cons, ih]
        rw [hzip chunks] at hb
        exact (readBatch_one_per_item limits overhead _ addresses chunks _ merged hchunks (by rw [List.length_map]) hb).1

/-- With a recorded exchange whose replies all list their items' errors, a batch write's
    loop sends every request once, in order, and keeps every reply. -/
theorem writeEach_recorded (respond : WriteRequest → WriteReply) (total : Nat) :
    ∀ (requests sent : List WriteRequest) (answered : Nat),
      (∀ request ∈ requests, ∃ errors, (respond request).itemErrors request.addresses.length = .ok errors) →
      (writeEach (recorded respond) total () answered requests).run.run sent =
        (.ok ((), requests.map fun r => (r.addresses.length, respond r)), sent ++ requests)
  | [], sent, _, _ => by simp [writeEach]; rfl
  | request :: rest, sent, answered, hall => by
    obtain ⟨errors, herrors⟩ := hall request (by simp)
    have ih := writeEach_recorded respond total rest (sent ++ [request])
      (answered + request.addresses.length) (fun r hr => hall r (by simp [hr]))
    simp only [StateT.run, ExceptT.run] at ih
    simp only [writeEach, ExceptT.run_bind]
    simp [recorded, ExceptT.run, ExceptT.mk, StateT.run, StateT.bind, StateT.pure, bind, pure, ih, herrors,
      orThrow, tryCatch, MonadExcept.tryCatch, tryCatchThe, MonadExceptOf.tryCatch, ExceptT.tryCatch,
      ExceptT.pure, ExceptT.bind, ExceptT.bindCont]
    done

/-- A batch write stops at the first reply that refuses its items as a whole: that
    request and the ones before it were sent, none after it. -/
theorem writeEach_stops (respond : WriteRequest → WriteReply) (total : Nat) (request : WriteRequest)
    (post : List WriteRequest) (e : LeanS7.DecodeError)
    (hrefused : (respond request).itemErrors request.addresses.length = .error e) :
    ∀ (pre sent : List WriteRequest) (answered : Nat),
      (∀ r ∈ pre, ∃ errors, (respond r).itemErrors r.addresses.length = .ok errors) →
      ∃ error, (writeEach (recorded respond) total () answered (pre ++ request :: post)).run.run sent =
        (.error error, sent ++ pre ++ [request])
  | [], sent, answered, _ => by
    simp only [List.nil_append, writeEach, ExceptT.run_bind]
    by_cases h0 : answered = 0 <;>
      simp [recorded, ExceptT.run, ExceptT.mk, StateT.run, StateT.bind, StateT.pure, bind, pure, hrefused,
        orThrow, tryCatch, MonadExcept.tryCatch, tryCatchThe, MonadExceptOf.tryCatch, ExceptT.tryCatch,
        ExceptT.bind, ExceptT.bindCont, h0, throw, throwThe, MonadExceptOf.throw]
    all_goals exact ⟨_, rfl⟩
  | r :: pre, sent, answered, hall => by
    obtain ⟨errors, herrors⟩ := hall r (by simp)
    obtain ⟨error, ih⟩ := writeEach_stops respond total request post e hrefused pre (sent ++ [r])
      (answered + r.addresses.length) (fun x hx => hall x (by simp [hx]))
    refine ⟨error, ?_⟩
    simp only [StateT.run, ExceptT.run] at ih
    simp only [List.cons_append, writeEach, ExceptT.run_bind]
    simp [recorded, ExceptT.run, ExceptT.mk, StateT.run, StateT.bind, StateT.pure, bind, pure, ih, herrors,
      orThrow, tryCatch, MonadExcept.tryCatch, tryCatchThe, MonadExceptOf.tryCatch, ExceptT.tryCatch,
      ExceptT.pure, ExceptT.bind, ExceptT.bindCont]

/-- With a recorded exchange whose replies all list their items' errors, a batch write
    sends exactly the planned requests, each once and in order, and returns the merge of
    their replies. -/
theorem writeBatchWith_recorded (respond : WriteRequest → WriteReply) (limits : BatchLimits)
    (overhead : Nat) (form : QualifierForm) (items : List (ItemAddress × Value))
    (requests : List WriteRequest) (h : planWrites limits overhead form items = .ok requests)
    (hall : ∀ request ∈ requests, ∃ errors, (respond request).itemErrors request.addresses.length = .ok errors) :
    (writeBatchWith () (recorded respond) limits overhead form items).run.run [] =
      ((match batchWriteErrors (requests.map fun r => (r.addresses.length, respond r)) with
        | .ok results => .ok ((), results)
        | .error e => .error (IO.userError s!"write results: {reprStr e}")), requests) := by
  have he := writeEach_recorded respond items.length requests [] 0 hall
  simp only [StateT.run, ExceptT.run] at he
  simp only [writeBatchWith, planOrThrow, h, ExceptT.run_bind]
  cases hb : batchWriteErrors (requests.map fun r => (r.addresses.length, respond r)) <;>
    simp [ExceptT.pure, ExceptT.run, ExceptT.mk, StateT.run, StateT.bind, StateT.pure, bind, pure, he, hb,
      orThrow, throw, throwThe, MonadExceptOf.throw] <;> rfl

/-- A batch write whose plan fails sends nothing. -/
theorem writeBatchWith_plan_error (respond : WriteRequest → WriteReply) (limits : BatchLimits)
    (overhead : Nat) (form : QualifierForm) (items : List (ItemAddress × Value)) (message : String)
    (h : planWrites limits overhead form items = .error message) :
    (writeBatchWith () (recorded respond) limits overhead form items).run.run [] =
      (.error (IO.userError message), []) := by
  simp only [writeBatchWith, planOrThrow, h]
  rfl

/-- A batch write whose replies all list their items' errors gives one entry per item
    (`writeBatch_one_per_item` through the real exchange loop). -/
theorem writeBatchWith_one_per_item (respond : WriteRequest → WriteReply) (limits : BatchLimits)
    (overhead : Nat) (form : QualifierForm) (items : List (ItemAddress × Value))
    (requests : List WriteRequest) (results : List (Option UInt64)) (sent : List WriteRequest)
    (hplan : planWrites limits overhead form items = .ok requests)
    (hall : ∀ request ∈ requests, ∃ errors, (respond request).itemErrors request.addresses.length = .ok errors)
    (h : (writeBatchWith () (recorded respond) limits overhead form items).run.run [] =
      (.ok ((), results), sent)) :
    sent = requests ∧ results.length = items.length := by
  rw [writeBatchWith_recorded respond limits overhead form items requests hplan hall] at h
  cases hb : batchWriteErrors (requests.map fun r => (r.addresses.length, respond r)) with
  | error e =>
    simp only [hb] at h
    have h1 := congrArg Prod.fst h
    cases h1
  | ok merged =>
    simp only [hb] at h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h1 h2
    subst h2
    obtain ⟨-, rfl⟩ := h1
    refine ⟨rfl, ?_⟩
    simp only [planWrites, Except.map] at hplan
    split at hplan
    · contradiction
    · rename_i chunks hchunks
      simp only [Except.ok.injEq] at hplan
      subst hplan
      have hzip : ∀ cs : List (List (ItemAddress × Value)),
          ((cs.map fun chunk => (WriteRequest.mk (chunk.map fun x => x.1) (chunk.map fun x => x.2) form 0)).map
            fun r => (r.addresses.length, respond r)) =
          (cs.map List.length).zip
            (cs.map fun chunk => respond (WriteRequest.mk (chunk.map fun x => x.1) (chunk.map fun x => x.2) form 0)) := by
        intro cs
        induction cs with
        | nil => rfl
        | cons c cs ih => simp only [List.map_cons, List.zip_cons_cons, ih, List.length_map]
      rw [hzip chunks] at hb
      exact (writeBatch_one_per_item limits overhead _ items chunks _ merged hchunks
        (by rw [List.length_map]) hb).1

end LeanS7CommPlus
