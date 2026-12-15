----------------------------- MODULE Lifecycle -----------------------------
(***************************************************************************)
(* A client session's life: connect, legitimate, renew the SessionKey,     *)
(* reconnect and close (s7commplus connect(), authenticate(),              *)
(* _session_key_refresh_loop, reconnect(), disconnect(); the Lean client's *)
(* Client.connect, legitimation, renewSessionKey, reconnect and close).    *)
(*                                                                         *)
(* Every step towards the PLC may fail. A failed handshake leaves the      *)
(* client closed; a refused password leaves the session as it was; a      *)
(* failed renewal is terminal for the session (it is closed and requests   *)
(* fail until a reconnect). connect() keeps the password it was given;    *)
(* authenticate() replaces it only once the PLC accepted the new one, and  *)
(* reconnect() legitimates the new session with it.                        *)
(***************************************************************************)
EXTENDS Naturals

CONSTANTS Passwords,   \* the passwords a user may try
          Right,       \* the one the PLC accepts
          MaxSteps     \* bound on user actions

VARIABLES
    state,        \* "closed", "handshake", "ready", "legitimating", "renewing"
    legitimated,  \* whether the session's access level was lowered by a right password
    accepted,     \* the password the PLC accepted in this session, or "none"
    remembered,   \* the password reconnect() uses, or "none"
    trying,       \* the password being tried
    usedParams,   \* connect() was called and disconnect() not since
    steps

vars == <<state, legitimated, accepted, remembered, trying, usedParams, steps>>

None == "none"

Init == /\ state = "closed" /\ legitimated = FALSE /\ accepted = None /\ remembered = None
        /\ trying = None /\ usedParams = FALSE /\ steps = 0

Step == steps < MaxSteps /\ steps' = steps + 1

(* connect(host, password=...): a new session, legitimated with the password if given. *)
Connect(p) ==
    /\ Step /\ state = "closed"
    /\ state' = "handshake" /\ trying' = p /\ usedParams' = TRUE
    /\ remembered' = p   \* the connect parameters keep the password given
    /\ UNCHANGED <<legitimated, accepted>>

(* reconnect(): the same parameters, the password that was accepted. *)
Reconnect ==
    /\ Step /\ usedParams /\ state \in {"closed", "ready"}
    /\ state' = "handshake" /\ trying' = remembered
    /\ legitimated' = FALSE /\ accepted' = None
    /\ UNCHANGED <<remembered, usedParams>>

HandshakeFails ==
    /\ state = "handshake"
    /\ state' = "closed" /\ legitimated' = FALSE /\ accepted' = None
    /\ UNCHANGED <<remembered, trying, usedParams, steps>>

HandshakeDone ==
    /\ state = "handshake"
    /\ state' = IF trying = None THEN "ready" ELSE "legitimating"
    /\ UNCHANGED <<legitimated, accepted, remembered, trying, usedParams, steps>>

(* authenticate(password) on a ready session. *)
Authenticate(p) ==
    /\ Step /\ state = "ready"
    /\ state' = "legitimating" /\ trying' = p
    /\ UNCHANGED <<legitimated, accepted, remembered, usedParams>>

(* The PLC answers the legitimation: it accepts the right password only. *)
Legitimated ==
    /\ state = "legitimating"
    /\ IF trying = Right
       THEN /\ legitimated' = TRUE /\ accepted' = trying /\ remembered' = trying
       ELSE UNCHANGED <<legitimated, accepted, remembered>>   \* refused: the session stays as it was
    /\ state' = "ready"
    /\ UNCHANGED <<trying, usedParams, steps>>

(* The transport fails during the legitimation: the session is gone. *)
LegitimationLost ==
    /\ state = "legitimating"
    /\ state' = "closed" /\ legitimated' = FALSE /\ accepted' = None
    /\ UNCHANGED <<remembered, trying, usedParams, steps>>

(* The renewal timer: under the request lock, on a ready session. *)
Renew ==
    /\ Step /\ state = "ready"
    /\ state' = "renewing"
    /\ UNCHANGED <<legitimated, accepted, remembered, trying, usedParams>>

RenewDone ==
    /\ state = "renewing"
    /\ \/ state' = "ready" /\ UNCHANGED <<legitimated, accepted>>
       \/ state' = "closed" /\ legitimated' = FALSE /\ accepted' = None   \* terminal for the session
    /\ UNCHANGED <<remembered, trying, usedParams, steps>>

(* disconnect(): closes and forgets the parameters. *)
Disconnect ==
    /\ Step /\ state \in {"ready", "closed"}
    /\ state' = "closed" /\ legitimated' = FALSE /\ accepted' = None
    /\ usedParams' = FALSE /\ remembered' = None
    /\ UNCHANGED trying

(* The PLC drops a ready session. *)
Dropped ==
    /\ state = "ready"
    /\ state' = "closed" /\ legitimated' = FALSE /\ accepted' = None
    /\ UNCHANGED <<remembered, trying, usedParams, steps>>

Idle == steps = MaxSteps /\ state \in {"closed", "ready"} /\ UNCHANGED vars

Next ==
    \/ \E p \in Passwords \cup {None} : Connect(p)
    \/ \E p \in Passwords : Authenticate(p)
    \/ Reconnect \/ HandshakeFails \/ HandshakeDone \/ Legitimated \/ LegitimationLost
    \/ Renew \/ RenewDone \/ Disconnect \/ Dropped \/ Idle

Spec == Init /\ [][Next]_vars
          /\ WF_vars(HandshakeFails \/ HandshakeDone) /\ WF_vars(Legitimated \/ LegitimationLost)
          /\ WF_vars(RenewDone)

-----------------------------------------------------------------------------
(* Only the right password, accepted in this session, leaves it legitimated. *)
LegitimatedOnlyByAcceptance == legitimated => (state \in {"ready", "renewing", "legitimating"} /\ accepted = Right)

(* authenticate() changes what a reconnect uses only when the PLC accepted the password. *)
RememberOnlyAccepted == (state = "ready" /\ accepted = Right) => remembered = Right

(* A closed session is never legitimated. *)
ClosedIsPlain == state = "closed" => ~legitimated

(* Every path that starts a handshake, legitimation or renewal ends closed or ready. *)
Settles == [](state \in {"handshake", "legitimating", "renewing"} => <>(state \in {"closed", "ready"}))
=============================================================================
