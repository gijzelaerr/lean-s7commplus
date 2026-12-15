---------------------------- MODULE Resubscribe ----------------------------
(***************************************************************************)
(* Data subscriptions across reconnects (s7commplus SubscriptionRegistry   *)
(* clear, pending_restore, mark_restored and Client.resubscribe).          *)
(*                                                                         *)
(* A subscription is named by what the user asked for (its items); the     *)
(* PLC's id changes with every session and is not modelled. When the       *)
(* session ends, clear() remembers the live subscriptions for              *)
(* resubscribe(); resubscribe() creates each remembered one again, and one *)
(* the PLC refuses stays remembered for a retry.                           *)
(*                                                                         *)
(* KeepPending: whether clear() keeps the subscriptions still waiting to   *)
(* be restored when others are live (FALSE is s7commplus 0.9.0: clear()    *)
(* replaces what it remembered by the live ones).                          *)
(***************************************************************************)
EXTENDS Naturals, FiniteSets

CONSTANTS Subs, MaxDrops, KeepPending

VARIABLES wanted, live, pending, connected, drops

vars == <<wanted, live, pending, connected, drops>>

Init == wanted = {} /\ live = {} /\ pending = {} /\ connected = TRUE /\ drops = 0

(* create_subscription *)
Subscribe(s) ==
    /\ connected /\ s \notin wanted
    /\ wanted' = wanted \cup {s}
    /\ live' = live \cup {s}
    /\ UNCHANGED <<pending, connected, drops>>

(* delete_subscription *)
Unsubscribe(s) ==
    /\ connected /\ s \in live
    /\ wanted' = wanted \ {s}
    /\ live' = live \ {s}
    /\ UNCHANGED <<pending, connected, drops>>

(* The session ends: clear() runs (on close and on reconnect). *)
Drop ==
    /\ connected /\ drops < MaxDrops
    /\ connected' = FALSE
    /\ drops' = drops + 1
    /\ pending' = IF live = {} THEN pending
                  ELSE IF KeepPending THEN pending \cup live ELSE live
    /\ live' = {}
    /\ UNCHANGED <<wanted>>

Reconnect ==
    /\ ~connected
    /\ connected' = TRUE
    /\ UNCHANGED <<wanted, live, pending, drops>>

(* resubscribe(): each remembered subscription is created again or refused. *)
Resubscribe ==
    /\ connected /\ pending # {}
    /\ \E restored \in SUBSET pending :
        /\ live' = live \cup restored
        /\ pending' = pending \ restored
    /\ UNCHANGED <<wanted, connected, drops>>

Next == \/ \E s \in Subs : Subscribe(s) \/ Unsubscribe(s)
        \/ Drop \/ Reconnect \/ Resubscribe

Spec == Init /\ [][Next]_vars

-----------------------------------------------------------------------------
(* No subscription the user still wants is forgotten: it is live or waits to be restored. *)
NoneForgotten == wanted \subseteq live \cup pending

(* Nothing is restored that the user deleted, and nothing is both live and waiting: a
   subscription is never created twice. *)
NoStrayRestore == (live \cup pending) \subseteq wanted /\ live \cap pending = {}

=============================================================================
