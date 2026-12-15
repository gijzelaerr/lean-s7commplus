import LeanS7CommPlus.KeyedSession

/-!
# Frames that arrive while the client waits for a reply

Besides the reply, a controller sends notifications of the session's subscriptions
(opcode `0x33`), and late replies to earlier requests, such as the reply some controllers
send to a subscription credit update. s7commplus `SessionCore._sort_incoming` decides
what to do with each frame, and `sortIncoming` decides it the same way:

- a notification is queued for the subscriptions (`Incoming.notification`);
- a response whose sequence number is one of the 32767 before the expected one is a
  stale reply and skipped (`Incoming.stale`);
- anything else that is a response, or shorter than a response header, is the reply;
- any other opcode is an error.

In a SessionKey session the frame is opened under the session key first, so a
notification is authenticated before it is queued. Without a key, the application data
of a V3 frame starts after its digest, as in s7commplus. SystemEvents are handled before
(`receiveReply`, `systemEventSkippable`).

The fuzzer kind `incoming` compares `sortIncoming` without a key with s7commplus.
-/

namespace LeanS7CommPlus

open LeanS7

inductive Incoming where
  | reply
  | stale
  | notification (message : ByteArray)

/-- The opcode of a notification (s7commplus `Opcode.NOTIFICATION`). -/
def notificationOpcodeByte : UInt8 := 0x33

/-- Whether `sequence` is one of the 32767 sequence numbers before `expected`
    (s7commplus `_is_stale_response_sequence`). -/
def staleSequence (sequence expected : UInt16) : Bool :=
  let distance := (expected - sequence).toNat
  0 < distance && distance < 0x8000

/-- The application data of a frame's first fragment: opened under the session key in a
    SessionKey session, otherwise the data after the header (and after the digest of a V3
    frame). -/
def incomingMessage (keyed : Option Keyed) (frame : ByteArray) : Except String ByteArray :=
  match keyed with
  | some keyed => (keyed.openReply frame).mapError fun error => s!"keyed frame: {reprStr error}"
  | none =>
    if frame.size < 4 then .error "frame shorter than its header"
    else if frame.get! 0 != 0x72 then .error "not an S7CommPlus frame"
    else
      let length := (frame.get! 2).toNat * 256 + (frame.get! 3).toNat
      let data := frame.extract 4 (4 + length)
      if frame.get! 1 == 0x03 && data.size > 0 then
        let digest := (data.get! 0).toNat
        if data.size ≤ 1 + digest then .error "truncated V3 integrity envelope"
        else .ok (data.extract (1 + digest) data.size)
      else .ok data

/-- What to do with a frame while waiting for the reply with sequence number `expected`. -/
def sortIncoming (keyed : Option Keyed) (expected : UInt16) (frame : ByteArray) : Except String Incoming := do
  let message ← incomingMessage keyed frame
  if message.size < 10 then return .reply
  let opcode := message.get! 0
  if opcode == notificationOpcodeByte then return .notification message
  unless isResponseOpcode opcode do
    throw s!"unexpected opcode {opcode} while waiting for a reply"
  let sequence := (message.get! 7).toUInt16 * 256 + (message.get! 8).toUInt16
  if staleSequence sequence expected then pure .stale else pure .reply

/-- A reply with the expected sequence number is never stale. -/
theorem staleSequence_self (sequence : UInt16) : staleSequence sequence sequence = false := by
  simp [staleSequence]

/-- A frame sorted as a notification carries the notification opcode first. -/
theorem sortIncoming_notification {keyed : Option Keyed} {expected : UInt16} {frame message : ByteArray}
    (h : sortIncoming keyed expected frame = .ok (.notification message)) :
    message.get! 0 = notificationOpcodeByte ∧ 10 ≤ message.size := by
  unfold sortIncoming at h
  simp only [bind, Except.bind] at h
  split at h
  · contradiction
  · rename_i data hdata
    by_cases hsize : data.size < 10
    · simp [hsize, pure, Except.pure] at h
    · simp only [hsize, ↓reduceIte] at h
      by_cases hop : (data.get! 0 == notificationOpcodeByte) = true
      · simp only [hop, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Incoming.notification.injEq] at h
        subst h
        exact ⟨by simpa using hop, by omega⟩
      · simp only [hop, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hr : isResponseOpcode (data.get! 0) = true
        · simp only [hr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure, Except.pure] at h
          split at h <;> simp at h
        · simp [hr, throw, throwThe, MonadExceptOf.throw] at h

end LeanS7CommPlus
