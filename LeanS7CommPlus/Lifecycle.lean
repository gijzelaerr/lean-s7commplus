/-!
# Reconnecting and auto-reconnect

What s7commplus's client does when a session is lost (s7commplus/client.py):

- `reconnect()` opens a new session with the parameters of the last `connect()`. The
  subscription registry is cleared, remembering the live data subscriptions
  (`SubscriptionRegistry.Registry.clear`), and the alarm subscriptions are forgotten; the
  change counter and relation id of the next subscription carry on.
- `resubscribe()` creates every remembered subscription again; one the PLC refuses stays
  remembered for a later attempt.
- With `auto_reconnect` a read that finds the connection dropped
  (`_retry_on_dropped_connection`) reconnects and runs once more. Only reads are retried: a
  lost write may have been applied, so it is never replayed. A timeout is not a dropped
  connection. `_recover_dropped_connection` decides: run again on a session another call
  already rebuilt, give up without connection parameters, stand down (raise) while data or
  alarm subscriptions depend on the session, give up within a second of the last automatic
  attempt, and otherwise rebuild the session.

`recover` is that decision and `withAutoReconnect` the wrapper, over any monad.
`withAutoReconnect_calls` and `withAutoReconnect_once`: the operation runs at most twice,
and exactly once when auto-reconnect is off or the operation is not a read.
-/

namespace LeanS7CommPlus.Lifecycle

/-- How long after an automatic reconnect attempt the next one is declined
    (s7commplus `_AUTO_RECONNECT_MIN_INTERVAL`, one second). -/
def minIntervalMs : Nat := 1000

/-- What `_recover_dropped_connection` looks at. -/
structure DropContext where
  /-- The session is still the one the read started on. -/
  sameSession : Bool
  /-- `connect()` parameters are kept (not after `disconnect()`). -/
  hasParameters : Bool
  /-- Live or remembered data subscriptions, or alarm subscriptions. -/
  dependents : Bool
  /-- Milliseconds since the last automatic attempt, `none` before the first. -/
  sinceLastAttemptMs : Option Nat
  deriving Repr

inductive Recovery where
  /-- Another call already rebuilt the session: run again on it. -/
  | retry
  /-- Rebuild the session, then run again. -/
  | rebuild
  /-- Raise: subscriptions depend on the session, the caller must rebuild it. -/
  | standDown
  /-- Hand the original error to the caller. -/
  | giveUp
  deriving BEq, DecidableEq, Repr

/-- s7commplus `_recover_dropped_connection`. -/
def recover (c : DropContext) : Recovery :=
  if !c.sameSession then .retry
  else if !c.hasParameters then .giveUp
  else if c.dependents then .standDown
  else match c.sinceLastAttemptMs with
    | some elapsed => if elapsed < minIntervalMs then .giveUp else .rebuild
    | none => .rebuild

/-- The outcome of an operation: its value, a dropped connection, or another failure. -/
inductive Outcome (α : Type) where
  | ok (value : α)
  | dropped (message : String)
  | failed (message : String)

/-- s7commplus `_retry_on_dropped_connection`: run `op`; when auto-reconnect is on, the
    operation is a read and the connection dropped, ask `onDrop` and run `op` once more
    unless it answers `standDown` or `giveUp` (`standDown` is reported as a failure). -/
def withAutoReconnect {m : Type → Type} [Monad m] {α : Type} (enabled read : Bool)
    (op : m (Outcome α)) (onDrop : String → m Recovery) : m (Outcome α) := do
  if !(enabled && read) then op else
  match ← op with
  | .dropped message =>
    match ← onDrop message with
    | .retry | .rebuild => op
    | .standDown => pure (.failed s!"connection lost while subscriptions depend on the session: {message}")
    | .giveUp => pure (.dropped message)
  | outcome => pure outcome

/-! ## Properties -/

theorem recover_moved (c : DropContext) (h : c.sameSession = false) : recover c = .retry := by
  simp [recover, h]

/-- Subscriptions that depend on the session are never rebuilt silently. -/
theorem recover_dependents (c : DropContext) (hsame : c.sameSession = true) (hdep : c.dependents = true) :
    recover c ≠ .rebuild := by
  unfold recover
  simp only [hsame, hdep, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split <;> simp

/-- Within a second of the last automatic attempt the session is not rebuilt. -/
theorem recover_recent (c : DropContext) (elapsed : Nat) (h : c.sinceLastAttemptMs = some elapsed)
    (hlt : elapsed < minIntervalMs) : recover c ≠ .rebuild := by
  unfold recover
  split <;> try simp
  split <;> try simp
  split <;> try simp
  simp [h, hlt]

/-- An operation that counts its runs in the state, and a decision that does not touch
    the count. -/
def counted {α : Type} (outcome : Nat → Outcome α) : StateM Nat (Outcome α) :=
  fun n => (outcome n, n + 1)

/-- The operation runs at most twice. -/
theorem withAutoReconnect_calls {α : Type} (enabled read : Bool) (outcome : Nat → Outcome α)
    (onDrop : String → Nat → Recovery) (start : Nat) :
    ((withAutoReconnect enabled read (counted outcome) (fun msg n => (onDrop msg n, n))).run start).2 ≤ start + 2 := by
  unfold withAutoReconnect
  by_cases h : (enabled && read) = true
  · simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    simp only [StateT.run, bind, StateT.bind, counted]
    cases hout : outcome start with
    | dropped message =>
      simp only [StateT.bind]
      cases onDrop message (start + 1) <;> simp [counted, pure, StateT.pure, bind]
    | ok value => simp [hout, pure, StateT.pure]
    | failed message => simp [hout, pure, StateT.pure]
  · simp only [Bool.not_eq_true] at h
    simp [h, StateT.run, counted]

/-- Without auto-reconnect, or for an operation that is not a read (a write), the
    operation runs exactly once. -/
theorem withAutoReconnect_once {α : Type} (enabled read : Bool) (outcome : Nat → Outcome α)
    (onDrop : String → Nat → Recovery) (start : Nat) (h : (enabled && read) = false) :
    ((withAutoReconnect enabled read (counted outcome) (fun msg n => (onDrop msg n, n))).run start).2 = start + 1 := by
  simp [withAutoReconnect, h, StateT.run, counted]

end LeanS7CommPlus.Lifecycle
