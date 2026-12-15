---------------------------- MODULE SequenceWrap ----------------------------
(***************************************************************************)
(* The 16-bit sequence number and the reply IntegrityId across the wrap,   *)
(* with the moduli scaled down (SeqMod for 2^16, IdMod for 2^32).          *)
(*                                                                         *)
(* The client sends one request at a time, numbered modulo SeqMod          *)
(* (s7commplus _next_sequence_number). Replies to the last Window requests *)
(* may still arrive late; one that precedes the expected number is stale   *)
(* (_is_stale_response_sequence, Dispatch.staleSequence: the distance      *)
(* back, modulo SeqMod, is between 1 and SeqMod/2 - 1). A read reply       *)
(* carries the request's IntegrityId plus its sequence number, modulo      *)
(* IdMod (replyIntegrityId); the controller adds the sequence number as    *)
(* sent, that is after the wrap (PlcAddsWrapped: no capture shows the      *)
(* controller after a wrap, so this is a named assumption).                *)
(***************************************************************************)
EXTENDS Naturals

CONSTANTS SeqMod, IdMod, Window, MaxRequests, PlcAddsWrapped

ASSUME SeqMod % 2 = 0 /\ Window < SeqMod \div 2

VARIABLES
    sent,      \* requests sent so far (unbounded count)
    readId     \* the read IntegrityId counter, modulo IdMod

vars == <<sent, readId>>

Seq(n) == n % SeqMod

Stale(sequence, expected) ==
    LET distance == (expected - sequence + SeqMod) % SeqMod IN 0 < distance /\ distance < SeqMod \div 2

(* The id of request number n (counted from 0): the read counter starts at 0. *)
IdOf(n) == n % IdMod

ClientExpects(n) == (IdOf(n) + Seq(n)) % IdMod
PlcSends(n) == IF PlcAddsWrapped THEN (IdOf(n) + Seq(n)) % IdMod ELSE (IdOf(n) + n) % IdMod

Init == sent = 0 /\ readId = 0

Send == /\ sent < MaxRequests
        /\ sent' = sent + 1
        /\ readId' = (readId + 1) % IdMod

Done == sent = MaxRequests /\ UNCHANGED vars

Next == Send \/ Done

Spec == Init /\ [][Next]_vars

-----------------------------------------------------------------------------
Current == sent - 1   \* the request the client waits for, once one was sent

(* The reply to the request in flight is never taken for a stale one. *)
CurrentNotStale == sent > 0 => ~Stale(Seq(Current), Seq(Current))

(* A late reply to any of the last Window requests is recognised as stale. *)
LateIsStale ==
    sent > 0 => \A k \in 1..Window : Current - k >= 0 => Stale(Seq(Current - k), Seq(Current))

(* The reply's IntegrityId is the one the client expects, across the wrap. *)
ReplyIdMatches == sent > 0 => PlcSends(Current) = ClientExpects(Current)

(* The read counter is the request count modulo IdMod. *)
CounterInStep == readId = sent % IdMod
=============================================================================
