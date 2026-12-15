------------------------------ MODULE Renewal ------------------------------
(***************************************************************************)
(* V1 SessionKey renewal with notifications in flight (s7commplus          *)
(* _renew_session_key_locked, _sort_incoming, receive_notification).       *)
(*                                                                         *)
(* The client runs one request at a time under its request lock. A        *)
(* renewal reads a challenge and writes a new SecurityKey with SetVariable *)
(* under the old key; the PLC answers under the old key and seals what it  *)
(* sends afterwards with the new one; the client installs the new key once *)
(* the reply opens. Meanwhile the PLC sends notifications of a             *)
(* subscription, sealed with the key it holds when it sends them. A        *)
(* notification that arrives while the client waits for a reply is         *)
(* verified and queued; receive_notification takes it from the queue      *)
(* later.                                                                  *)
(*                                                                         *)
(* ReverifyQueued: whether a queued notification is verified again, with   *)
(* the key of that moment, when it is taken from the queue (s7commplus     *)
(* 0.9.0 does: async_client.receive_notification and                       *)
(* connection._receive_notification_frame call _verified_incoming_data).   *)
(***************************************************************************)
EXTENDS Naturals, Sequences

CONSTANTS MaxRenewals, MaxNotifications, MaxReads, ReverifyQueued

VARIABLES
    client,       \* "idle", "read", "challenge" or "setkey": what the client waits for
    ck,           \* the key the client seals and opens with
    pk,           \* the key the PLC accepts and seals with
    toPlc,        \* requests on the wire: [kind, key, newKey]
    toClient,     \* frames on the wire: [kind ("reply" or "notification"), key]
    queue,        \* notifications verified while waiting, as the key they were sealed with
    readId, writeId,  \* the IntegrityId counters
    usedRead, usedWrite,
    renewals, notifications, reads,
    integrityFailure,  \* the client refused a frame of its own session
    plcRefused,        \* the PLC got a request sealed with a key it does not hold
    duplicateId        \* an IntegrityId was used twice in one class

vars == <<client, ck, pk, toPlc, toClient, queue, readId, writeId, usedRead, usedWrite,
          renewals, notifications, reads, integrityFailure, plcRefused, duplicateId>>

Init ==
    /\ client = "idle" /\ ck = 0 /\ pk = 0
    /\ toPlc = <<>> /\ toClient = <<>> /\ queue = <<>>
    /\ readId = 0 /\ writeId = 0 /\ usedRead = {} /\ usedWrite = {}
    /\ renewals = 0 /\ notifications = 0 /\ reads = 0
    /\ integrityFailure = FALSE /\ plcRefused = FALSE /\ duplicateId = FALSE

Alive == ~integrityFailure /\ ~plcRefused

UseRead == /\ readId' = readId + 1
           /\ usedRead' = usedRead \cup {readId}
           /\ duplicateId' = (duplicateId \/ readId \in usedRead)
           /\ UNCHANGED <<writeId, usedWrite>>
UseWrite == /\ writeId' = writeId + 1
            /\ usedWrite' = usedWrite \cup {writeId}
            /\ duplicateId' = (duplicateId \/ writeId \in usedWrite)
            /\ UNCHANGED <<readId, usedRead>>

(* A read (GetMultiVariables), sealed with the client's key. *)
SendRead ==
    /\ Alive /\ client = "idle" /\ reads < MaxReads
    /\ toPlc' = Append(toPlc, [kind |-> "read", key |-> ck, newKey |-> ck])
    /\ client' = "read"
    /\ reads' = reads + 1
    /\ UseRead
    /\ UNCHANGED <<ck, pk, toClient, queue, renewals, notifications, integrityFailure, plcRefused>>

(* The renewal timer fires: read a challenge (GetVarSubStreamed) under the old key. *)
StartRenewal ==
    /\ Alive /\ client = "idle" /\ renewals < MaxRenewals
    /\ toPlc' = Append(toPlc, [kind |-> "challenge", key |-> ck, newKey |-> ck])
    /\ client' = "challenge"
    /\ renewals' = renewals + 1
    /\ UseRead
    /\ UNCHANGED <<ck, pk, toClient, queue, notifications, reads, integrityFailure, plcRefused>>

(* The PLC handles the next request: refused under a key it does not hold; a SecurityKey
   write is answered under the old key, and the new key holds from then on. *)
PlcHandle ==
    /\ Alive /\ toPlc # <<>>
    /\ LET r == Head(toPlc) IN
        /\ toPlc' = Tail(toPlc)
        /\ IF r.key # pk
           THEN /\ plcRefused' = TRUE
                /\ UNCHANGED <<toClient, pk>>
           ELSE /\ toClient' = Append(toClient, [kind |-> "reply", key |-> pk])
                /\ pk' = r.newKey
                /\ UNCHANGED plcRefused
    /\ UNCHANGED <<client, ck, queue, readId, writeId, usedRead, usedWrite, renewals,
                   notifications, reads, integrityFailure, duplicateId>>

(* The PLC sends a notification under the key it holds. *)
PlcNotify ==
    /\ Alive /\ notifications < MaxNotifications
    /\ toClient' = Append(toClient, [kind |-> "notification", key |-> pk])
    /\ notifications' = notifications + 1
    /\ UNCHANGED <<client, ck, pk, toPlc, queue, readId, writeId, usedRead, usedWrite, renewals,
                   reads, integrityFailure, plcRefused, duplicateId>>

Verify(f) == f.key = ck

(* _sort_incoming while waiting: a notification is verified and queued. *)
QueueNotification ==
    /\ Alive /\ client # "idle" /\ toClient # <<>>
    /\ Head(toClient).kind = "notification"
    /\ toClient' = Tail(toClient)
    /\ IF Verify(Head(toClient))
       THEN /\ queue' = Append(queue, Head(toClient).key)
            /\ UNCHANGED integrityFailure
       ELSE /\ integrityFailure' = TRUE
            /\ UNCHANGED queue
    /\ UNCHANGED <<client, ck, pk, toPlc, readId, writeId, usedRead, usedWrite, renewals,
                   notifications, reads, plcRefused, duplicateId>>

(* The reply the client waits for. *)
Reply ==
    /\ Alive /\ client # "idle" /\ toClient # <<>>
    /\ Head(toClient).kind = "reply"
    /\ toClient' = Tail(toClient)
    /\ IF ~Verify(Head(toClient))
       THEN /\ integrityFailure' = TRUE
            /\ UNCHANGED <<client, ck, toPlc, readId, writeId, usedRead, usedWrite, duplicateId>>
       ELSE /\ UNCHANGED integrityFailure
            /\ CASE client = "read" ->
                      /\ client' = "idle"
                      /\ UNCHANGED <<ck, toPlc, readId, writeId, usedRead, usedWrite, duplicateId>>
                 [] client = "challenge" ->
                      \* write the SecurityKey of the next key, under the old one
                      /\ toPlc' = Append(toPlc, [kind |-> "setkey", key |-> ck, newKey |-> ck + 1])
                      /\ client' = "setkey"
                      /\ UseWrite
                      /\ UNCHANGED ck
                 [] client = "setkey" ->
                      \* _renewed: install the new key once the reply opened
                      /\ ck' = ck + 1
                      /\ client' = "idle"
                      /\ UNCHANGED <<toPlc, readId, writeId, usedRead, usedWrite, duplicateId>>
    /\ UNCHANGED <<pk, queue, renewals, notifications, reads, plcRefused>>

(* receive_notification: take a queued notification, or read the next frame. *)
TakeQueued ==
    /\ Alive /\ client = "idle" /\ queue # <<>>
    /\ queue' = Tail(queue)
    /\ integrityFailure' = (ReverifyQueued /\ Head(queue) # ck)
    /\ UNCHANGED <<client, ck, pk, toPlc, toClient, readId, writeId, usedRead, usedWrite, renewals,
                   notifications, reads, plcRefused, duplicateId>>

TakeFromWire ==
    /\ Alive /\ client = "idle" /\ queue = <<>> /\ toClient # <<>>
    /\ Head(toClient).kind = "notification"
    /\ toClient' = Tail(toClient)
    /\ integrityFailure' = ~Verify(Head(toClient))
    /\ UNCHANGED <<client, ck, pk, toPlc, queue, readId, writeId, usedRead, usedWrite, renewals,
                   notifications, reads, plcRefused, duplicateId>>

Done == (~Alive \/ (client = "idle" /\ toPlc = <<>> /\ toClient = <<>> /\ queue = <<>>
                    /\ renewals = MaxRenewals /\ notifications = MaxNotifications /\ reads = MaxReads))
        /\ UNCHANGED vars

Next == SendRead \/ StartRenewal \/ PlcHandle \/ PlcNotify \/ QueueNotification \/ Reply
        \/ TakeQueued \/ TakeFromWire \/ Done

Spec == Init /\ [][Next]_vars /\ WF_vars(Next)

-----------------------------------------------------------------------------
(* No request is sealed with a key the PLC no longer accepts. *)
PlcAcceptsEveryRequest == ~plcRefused

(* The client opens every frame of its own session, across the key switch. *)
ClientOpensEveryFrame == ~integrityFailure

(* The counters never repeat across the switch. *)
IdsNeverRepeat == ~duplicateId

(* The client's key is the PLC's or, between the PLC's switch and the reply, the one before. *)
KeysInStep == pk = ck \/ pk = ck + 1
=============================================================================
