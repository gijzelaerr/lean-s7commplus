import LeanS7CommPlus.TlsLegitimation

/-!
# Confirming a SessionKey legitimation

A password legitimation in a V1 SessionKey session (`LeanS7CommPlus.Legitimation`) is
checked the way the TLS exchange is (`LeanS7CommPlus.TlsLegitimation`): the client reads
the effective protection level (address 1842) before it, legitimates only when the level
is above full access (1), and reads the level again afterwards. The legitimation succeeded
only if the PLC accepted the answer and the level dropped.

s7commplus legitimates a SessionKey session without reading the level first
(`connection.py`: activation, `_post_auth_legitimation`, the IntegrityId skip, then one
level read). The read before is the one TIA Portal sends: in a capture of TIA Portal going
online with a CPU 1211C FW V4.5.2 configured as V4.2 (key family 01, access-level password;
MMTEC lab, 2026-12-01, `CPU1_FW42_OnlineDiagnostics.pcapng`), it reads address 1842 with
the generic GetVarSubstreamed layout before the challenge read, and the CPU answers a
scalar UDInt 3. The request is the one s7commplus builds for its own level read
(`_protection_level_payload`, IntegrityId before four fill bytes).

The decisions reuse the TLS ones: `decodeProtectionLevel` reads the level, and
`legitimationOutcome` decides whether it dropped, so `keyedLegitimationOutcome_ok_iff`
follows from `legitimationOutcome_ok_iff`.
-/

namespace LeanS7CommPlus

/-- What a keyed legitimation did. Each constructor carries the fact that justifies it. -/
inductive KeyedLegitimation where
  /-- The PLC already grants full access: nothing was sent. -/
  | notNeeded (level : UInt32) (full : level ≤ 1)
  /-- The PLC accepted the answer and the protection level dropped. -/
  | legitimated (before after : UInt32) (dropped : after < before)

/-- The level a keyed legitimation leaves the session at. -/
def KeyedLegitimation.level : KeyedLegitimation → UInt32
  | .notNeeded level _ => level
  | .legitimated _ after _ => after

/-- The verdict on a keyed legitimation from the level before it, the reply to the
    answer, and the level read after it: refused when the reply names refused
    credentials or is negative (`legitimationRefused`), otherwise `legitimationOutcome`. -/
def keyedLegitimationOutcome (before : UInt32) (reply : ByteArray) (after : Option UInt32) :
    Except LegitimationError Unit :=
  if legitimationRefused reply then
    let code := match decodeReturnValue reply with
      | .ok value => s!": return_value=0x{hexUpper value}"
      | .error _ => ""
    .error (.wrongPassword s!"the controller refused the legitimation (wrong password?){code}")
  else legitimationOutcome before after

/-- A keyed legitimation succeeds exactly when the PLC did not refuse the answer and the
    level read after it is below the one before. -/
theorem keyedLegitimationOutcome_ok_iff (before : UInt32) (reply : ByteArray) (after : Option UInt32) :
    keyedLegitimationOutcome before reply after = .ok () ↔
      legitimationRefused reply = false ∧ ∃ level, after = some level ∧ level < before := by
  unfold keyedLegitimationOutcome
  by_cases h : legitimationRefused reply = true
  · simp [h]
  · have h : legitimationRefused reply = false := by simpa using h
    simp only [h, Bool.false_eq_true, ite_false, true_and]
    exact legitimationOutcome_ok_iff before after

/-- The read of the effective protection level, before and after a keyed legitimation. -/
def protectionLevelRead : Request := .getVarSubstreamed AttributeId.effectiveProtectionLevel

/-- Legitimate a keyed session with a password, sending each request with `send`, which
    returns the reply payload:

    1. read the protection level; fail when the PLC does not report one, and stop when it
       already grants full access (1 or lower);
    2. read the challenge with `challengeRead`, build the answer with `answer`, and send
       it; fail when the PLC refuses it;
    3. `skip` the IntegrityIds that follow a legitimation (`Keyed.skipAfterLegitimation`,
       told whether an answer was sent), read the level again, and fail unless it
       dropped.

    In the full-access case the level is read again after the skip too, as a session
    without a password reads it. -/
def legitimateKeyed {m : Type → Type} [Monad m] (send : Request → m ByteArray) (challengeRead : Request)
    (answer : ByteArray → m ByteArray) (skip : Bool → m Unit) :
    m (Except LegitimationError KeyedLegitimation) := do
  let before := (decodeProtectionLevel (← send protectionLevelRead)).toOption
  match before with
  | none => pure (.error (.failed "PLC does not report a protection level, so legitimation cannot be verified"))
  | some before =>
    if full : before ≤ 1 then
      skip false
      let _ ← send protectionLevelRead
      pure (.ok (.notNeeded before full))
    else
      match decodeLegitimationChallenge (← send challengeRead) with
      | .error error => pure (.error (.failed s!"legitimation challenge: {reprStr error}"))
      | .ok challenge =>
        if challenge.size ≠ 20 then
          pure (.error (.failed s!"legitimation challenge of {challenge.size} bytes, expected 20"))
        else
          let reply ← send (.legitimate (← answer challenge))
          if legitimationRefused reply then
            pure (match keyedLegitimationOutcome before reply none with
              | .error error => .error error
              | .ok () => .error (.failed "the controller refused the legitimation"))
          else
            skip true
            let after := (decodeProtectionLevel (← send protectionLevelRead)).toOption
            match after with
            | none => pure (.error (.failed
                "Legitimation outcome is unverifiable: the PLC stopped reporting its protection level"))
            | some after =>
              match h : keyedLegitimationOutcome before reply (some after) with
              | .error error => pure (.error error)
              | .ok () =>
                have dropped : after < before := by
                  obtain ⟨-, level, hlevel, hlt⟩ := (keyedLegitimationOutcome_ok_iff _ _ _).mp h
                  cases hlevel
                  exact hlt
                pure (.ok (.legitimated before after dropped))

end LeanS7CommPlus
