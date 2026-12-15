---------------------------- MODULE AsyncClient ----------------------------
(***************************************************************************)
(* The asyncio client of s7commplus (async_client.py, async_connection.py) *)
(* with several tasks sharing one connection: the request lock, replies    *)
(* matched by sequence number, a PLC that drops the connection, and the    *)
(* auto-reconnect of a read (_retry_on_dropped_connection,                 *)
(* _recover_dropped_connection, _rebuild_session).                         *)
(*                                                                         *)
(* A session is numbered by its generation. A task holding the request     *)
(* lock sends on the current session and waits for the reply with its      *)
(* sequence number; the PLC answers or drops the connection. A task that   *)
(* sees a drop takes the reconnect lock: if the generation moved, another  *)
(* task already rebuilt the session and it retries; otherwise it rebuilds  *)
(* the session itself, while the other tasks' requests fail with "Not      *)
(* connected" (_blocked_by_rebuild), then retries once.                    *)
(***************************************************************************)
EXTENDS Naturals, FiniteSets, Sequences

CONSTANTS Tasks,       \* the tasks reading through the client
          MaxDrops     \* how many times the PLC may drop the connection or not answer

None == "none"

VARIABLES
    pc,          \* each task's step
    attempt,     \* 0 before the first try, 1 on the retry after a drop
    started,     \* the generation a task's current try started on
    pending,     \* the sequence number a task waits for, or 0
    lock,        \* the request lock's holder, or None
    rlock,       \* the reconnect lock's holder, or None
    rebuilder,   \* the task rebuilding the session, or None
    generation,  \* the session's generation
    connected,   \* whether the session is up
    seq,         \* the last sequence number used on the session
    inflight,    \* requests on the wire: [task, gen, seq]
    replies,     \* replies on the wire: [gen, seq]
    received,    \* history: replies each task took, as [gen, seq, sentGen, sentSeq]
    sentClosed,  \* history: TRUE once a request was sent on a closed session
    drops        \* drops and timeouts so far

vars == <<pc, attempt, started, pending, lock, rlock, rebuilder, generation, connected,
          seq, inflight, replies, received, sentClosed, drops>>

Init ==
    /\ pc = [t \in Tasks |-> "start"]
    /\ attempt = [t \in Tasks |-> 0]
    /\ started = [t \in Tasks |-> 0]
    /\ pending = [t \in Tasks |-> 0]
    /\ lock = None
    /\ rlock = None
    /\ rebuilder = None
    /\ generation = 0
    /\ connected = TRUE
    /\ seq = 0
    /\ inflight = {}
    /\ replies = {}
    /\ received = [t \in Tasks |-> {}]
    /\ sentClosed = FALSE
    /\ drops = 0

Blocked(t) == rebuilder # None /\ rebuilder # t

(* A try: note the generation (the decorator reads it before the operation). *)
Start(t) ==
    /\ pc[t] = "start"
    /\ started' = [started EXCEPT ![t] = generation]
    /\ pc' = [pc EXCEPT ![t] = "lock"]
    /\ UNCHANGED <<attempt, pending, lock, rlock, rebuilder, generation, connected, seq,
                   inflight, replies, received, sentClosed, drops>>

(* send_request: take the request lock, check the session, send. *)
Send(t) ==
    /\ pc[t] = "lock"
    /\ lock = None
    /\ IF connected /\ ~Blocked(t)
       THEN /\ lock' = t
            /\ seq' = seq + 1
            /\ pending' = [pending EXCEPT ![t] = seq + 1]
            /\ inflight' = inflight \cup {[task |-> t, gen |-> generation, seq |-> seq + 1]}
            /\ sentClosed' = (sentClosed \/ ~connected)
            /\ pc' = [pc EXCEPT ![t] = "wait"]
       ELSE \* S7NotConnectedError: a connection error, handled as a drop
            /\ pc' = [pc EXCEPT ![t] = "dropped"]
            /\ UNCHANGED <<lock, seq, pending, inflight, sentClosed>>
    /\ UNCHANGED <<attempt, started, rlock, rebuilder, generation, connected, replies, received, drops>>

(* The PLC answers a request of the live session. *)
Answer ==
    /\ connected
    /\ \E r \in inflight :
        /\ r.gen = generation
        /\ inflight' = inflight \ {r}
        /\ replies' = replies \cup {[gen |-> r.gen, seq |-> r.seq]}
    /\ UNCHANGED <<pc, attempt, started, pending, lock, rlock, rebuilder, generation, connected,
                   seq, received, sentClosed, drops>>

(* The lock holder reads the frame with its sequence number from its session. *)
Receive(t) ==
    /\ pc[t] = "wait"
    /\ lock = t
    /\ connected
    /\ \E m \in replies :
        /\ m.gen = generation
        /\ m.seq = pending[t]
        /\ replies' = replies \ {m}
        /\ received' = [received EXCEPT ![t] = @ \cup {[gen |-> m.gen, seq |-> m.seq,
                                                         sentGen |-> generation, sentSeq |-> pending[t]]}]
    /\ lock' = None
    /\ pending' = [pending EXCEPT ![t] = 0]
    /\ pc' = [pc EXCEPT ![t] = "done"]
    /\ UNCHANGED <<attempt, started, rlock, rebuilder, generation, connected, seq, inflight,
                   sentClosed, drops>>

(* The PLC drops the connection: everything on the wire is lost. *)
Drop ==
    /\ connected
    /\ drops < MaxDrops
    /\ connected' = FALSE
    /\ inflight' = {}
    /\ replies' = {}
    /\ drops' = drops + 1
    /\ UNCHANGED <<pc, attempt, started, pending, lock, rlock, rebuilder, generation, seq,
                   received, sentClosed>>

(* The waiting task sees the drop and releases the request lock. *)
SeeDrop(t) ==
    /\ pc[t] = "wait"
    /\ lock = t
    /\ ~connected
    /\ lock' = None
    /\ pending' = [pending EXCEPT ![t] = 0]
    /\ pc' = [pc EXCEPT ![t] = "dropped"]
    /\ UNCHANGED <<attempt, started, rlock, rebuilder, generation, connected, seq, inflight,
                   replies, received, sentClosed, drops>>

(* _receive_bounded: no reply in time. The session is closed before S7TimeoutError is
   raised, so a late reply can never be read as the answer to a later request. A timeout
   is not a connection error: the read fails without a reconnect. *)
Timeout(t) ==
    /\ pc[t] = "wait"
    /\ lock = t
    /\ connected
    /\ drops < MaxDrops
    /\ connected' = FALSE
    /\ inflight' = {}
    /\ replies' = {}
    /\ drops' = drops + 1
    /\ lock' = None
    /\ pending' = [pending EXCEPT ![t] = 0]
    /\ pc' = [pc EXCEPT ![t] = "failed"]
    /\ UNCHANGED <<attempt, started, rlock, rebuilder, generation, seq, received, sentClosed>>

(* _retry_on_dropped_connection: a second drop is handed to the caller. *)
GiveUp(t) ==
    /\ pc[t] = "dropped"
    /\ attempt[t] = 1
    /\ pc' = [pc EXCEPT ![t] = "failed"]
    /\ UNCHANGED <<attempt, started, pending, lock, rlock, rebuilder, generation, connected, seq,
                   inflight, replies, received, sentClosed, drops>>

(* _recover_dropped_connection: take the reconnect lock (tasks queue on it). *)
Recover(t) ==
    /\ pc[t] = "dropped"
    /\ attempt[t] = 0
    /\ rlock = None
    /\ IF generation # started[t]
       THEN \* another task rebuilt the session: retry on it
            /\ rlock' = None
            /\ attempt' = [attempt EXCEPT ![t] = 1]
            /\ pc' = [pc EXCEPT ![t] = "start"]
            /\ UNCHANGED rebuilder
       ELSE /\ rlock' = t
            /\ rebuilder' = t
            /\ pc' = [pc EXCEPT ![t] = "rebuild"]
            /\ UNCHANGED attempt
    /\ UNCHANGED <<started, pending, lock, generation, connected, seq, inflight, replies,
                   received, sentClosed, drops>>

(* _rebuild_session: close (taking the request lock, as _close does), open, next generation. *)
Rebuild(t) ==
    /\ pc[t] = "rebuild"
    /\ lock = None
    /\ connected' = TRUE
    /\ generation' = generation + 1
    /\ seq' = 0
    /\ inflight' = {}
    /\ replies' = {}
    /\ rebuilder' = None
    /\ rlock' = None
    /\ attempt' = [attempt EXCEPT ![t] = 1]
    /\ pc' = [pc EXCEPT ![t] = "start"]
    /\ UNCHANGED <<started, pending, lock, received, sentClosed, drops>>

(* A timeout or reset seen by the lock holder while the session is up but its reply
   was lost with an earlier session cannot happen: a drop clears the wire. *)

(* Every task finished: the behaviour stutters (not a deadlock). *)
Terminated == (\A t \in Tasks : pc[t] \in {"done", "failed"}) /\ UNCHANGED vars

Next ==
    \/ Answer \/ Drop \/ Terminated
    \/ \E t \in Tasks : Start(t) \/ Send(t) \/ Receive(t) \/ SeeDrop(t) \/ GiveUp(t)
                        \/ Recover(t) \/ Rebuild(t) \/ Timeout(t)

Fairness ==
    /\ WF_vars(Answer)
    /\ \A t \in Tasks : WF_vars(Start(t)) /\ WF_vars(Send(t)) /\ WF_vars(Receive(t))
                        /\ WF_vars(SeeDrop(t)) /\ WF_vars(GiveUp(t)) /\ WF_vars(Recover(t))
                        /\ WF_vars(Rebuild(t))

Spec == Init /\ [][Next]_vars /\ Fairness

-----------------------------------------------------------------------------
TypeOK ==
    /\ pc \in [Tasks -> {"start", "lock", "wait", "dropped", "rebuild", "done", "failed"}]
    /\ lock \in Tasks \cup {None}
    /\ rlock \in Tasks \cup {None}
    /\ rebuilder \in Tasks \cup {None}
    /\ attempt \in [Tasks -> {0, 1}]

(* No reply reaches the wrong task: every reply a task took is the one to its own request,
   on the session it sent on. *)
NoWrongReply ==
    \A t \in Tasks : \A r \in received[t] : r.gen = r.sentGen /\ r.seq = r.sentSeq

(* No request runs on a closed session. *)
NoSendOnClosed == ~sentClosed

(* One request on the wire at a time per session: the lock serialises them. *)
OneAtATime == Cardinality({r \in inflight : r.gen = generation}) <= 1

(* Only the rebuilding task may hold the reconnect lock while rebuilding. *)
RebuildExclusive == rebuilder # None => rlock = rebuilder

(* Waiting tasks finish or fail. *)
AllFinish == <>(\A t \in Tasks : pc[t] \in {"done", "failed"})

(* A read fails only after the PLC dropped the connection or did not answer. *)
FailsOnlyOnDrop == (\E t \in Tasks : pc[t] = "failed") => drops > 0
=============================================================================
