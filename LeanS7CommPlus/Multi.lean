import LeanS7CommPlus.Batch
import LeanS7CommPlus.Symbols

/-!
# Reading and writing several items at once

The client's multi-item operations, as s7commplus's `db_read_multi`, `db_write_multi`,
`read_symbolic_multi`, `read_tags` and `write_tags`: the batch is planned first
(`planRequests`), so an item too large for any request is refused before anything is
sent; the requests go out in order; the replies merge into one result per item, in
order (`batchReadResults`, `batchWriteErrors`).

A read item's result is its value or its PLC error. A write item's result is `none`
when the PLC accepted it, or its PLC error. A batch over several requests is not atomic.
If a request fails (connection, timeout, a reply that cannot be read) after the first
one was answered, the write stops with an error that names the items that may or may
not have been written and the ones never sent, as s7commplus's `S7WriteError` does.

`readBatchWith` and `writeBatchWith` take the exchange as a function. The operations
below run on any `PlcSession`, so the TLS client shares them.
-/

namespace LeanS7CommPlus

open LeanS7

private def orThrow [Repr ε] (label : String) (result : Except ε α) : IO α :=
  match result with
  | .ok value => pure value
  | .error error => throw <| IO.userError s!"{label}: {reprStr error}"

/-- The requests of a batch read of `addresses`. -/
def planReads (limits : BatchLimits) (overhead : Nat) (form : QualifierForm)
    (addresses : List ItemAddress) : Except String (List ReadRequest) :=
  let build (chunk : List ItemAddress) : ReadRequest := { addresses := chunk, form, keyQualifier := 0 }
  (planRequests limits overhead (fun chunk => ((build chunk).encode none).size) addresses).map
    (·.map build)

/-- The requests of a batch write of `items`. -/
def planWrites (limits : BatchLimits) (overhead : Nat) (form : QualifierForm)
    (items : List (ItemAddress × Value)) : Except String (List WriteRequest) :=
  let build (chunk : List (ItemAddress × Value)) : WriteRequest :=
    { addresses := chunk.map (·.1), values := chunk.map (·.2), form, keyQualifier := 0 }
  (planRequests limits overhead (fun chunk => ((build chunk).encode none).size) items).map
    (·.map build)

/-- Read `addresses` in as few requests as `limits` allow, with `exchange` sending one
    GetMultiVariables request and decoding its reply. -/
def readBatchWith {σ : Type} (state : σ) (exchange : σ → ReadRequest → IO (σ × ReadReply))
    (limits : BatchLimits) (overhead : Nat) (form : QualifierForm) (addresses : List ItemAddress) :
    IO (σ × List ItemResult) := do
  let requests ← match planReads limits overhead form addresses with
    | .ok requests => pure requests
    | .error message => throw <| IO.userError message
  let mut state := state
  let mut replies : Array (Nat × ReadReply) := #[]
  for request in requests do
    let (next, reply) ← exchange state request
    state := next
    replies := replies.push (request.addresses.length, reply)
  pure (state, ← orThrow "read results" (batchReadResults replies.toList))

/-- The message for a batch write that `error` stopped after `answered` of `total` items,
    with `count` items in the request in flight (s7commplus `_write_interrupted`). -/
def writeInterrupted (answered count total : Nat) (error : IO.Error) : String :=
  let notSent := if answered + count < total then
      s!" and items {answered + count + 1}-{total} were not sent"
    else ""
  s!"Write interrupted after {answered} of {total} items were answered: items " ++
    s!"{answered + 1}-{answered + count} may or may not have been written{notSent} ({error})"

/-- Write `items` in as few requests as `limits` allow, with `exchange` sending one
    SetMultiVariables request and decoding its reply. -/
def writeBatchWith {σ : Type} (state : σ) (exchange : σ → WriteRequest → IO (σ × WriteReply))
    (limits : BatchLimits) (overhead : Nat) (form : QualifierForm)
    (items : List (ItemAddress × Value)) : IO (σ × List (Option UInt64)) := do
  let requests ← match planWrites limits overhead form items with
    | .ok requests => pure requests
    | .error message => throw <| IO.userError message
  let mut state := state
  let mut replies : Array (Nat × WriteReply) := #[]
  let mut answered := 0
  for request in requests do
    let count := request.addresses.length
    try
      let (next, reply) ← exchange state request
      let _ ← orThrow "write results" (reply.itemErrors count)
      state := next
      replies := replies.push (count, reply)
      answered := answered + count
    catch error =>
      if answered == 0 then throw error
      throw <| IO.userError (writeInterrupted answered count items.length error)
  pure (state, ← orThrow "write results" (batchWriteErrors replies.toList))

/-- The bytes of a read result, as s7commplus returns them (`decode_pvalue_to_bytes`). -/
def ItemResult.bytes (result : ItemResult) : Except UInt64 ByteArray :=
  result.map Value.rawBytes

namespace PlcSession

variable {σ : Type} [PlcSession σ]

/-- Read the items at `addresses`: one result per address, in order. -/
def readItems (session : σ) (addresses : List ItemAddress) (limits : BatchLimits := {}) :
    IO (σ × List ItemResult) :=
  readBatchWith session readExchange limits (frameOverhead session) (qualifierForm session) addresses

/-- Write values to items: for each, in order, `none` if the PLC accepted it, else its
    PLC error. -/
def writeItems (session : σ) (items : List (ItemAddress × Value)) (limits : BatchLimits := {}) :
    IO (σ × List (Option UInt64)) :=
  writeBatchWith session writeExchange limits (frameOverhead session) (qualifierForm session) items

/-- Read several data-block ranges `(db, start, size)`: per range, its bytes or its PLC
    error (s7commplus `db_read_multi`). -/
def readDbMulti (session : σ) (ranges : List (UInt16 × UInt32 × UInt32)) (limits : BatchLimits := {}) :
    IO (σ × List (Except UInt64 ByteArray)) := do
  let (session, results) ← readItems session
    (ranges.map fun (db, start, size) => ItemAddress.db db start size) limits
  pure (session, results.map ItemResult.bytes)

/-- Write bytes at several data-block offsets `(db, start, data)`, each as a BLOB
    (s7commplus `db_write_multi`): per item, `none` or its PLC error. -/
def writeDbMulti (session : σ) (items : List (UInt16 × UInt32 × ByteArray)) (limits : BatchLimits := {}) :
    IO (σ × List (Option UInt64)) :=
  writeItems session (items.map fun (db, start, data) =>
    (ItemAddress.db db start (UInt32.ofNat data.size), .scalar (.blob 0 data))) limits

/-- Read several variables by access area and LID path (s7commplus
    `read_symbolic_multi`): per variable, its value or its PLC error. -/
def readSymbolicMulti (session : σ) (variables : List (UInt32 × List UInt32))
    (limits : BatchLimits := {}) : IO (σ × List ItemResult) :=
  readItems session (variables.map fun (area, lids) => ItemAddress.symbolic area lids) limits

/-- Write typed values to several variables by access area and LID path, as s7commplus
    `write_tags` sends them once it has the PValue type: per variable, `none` or its PLC
    error. -/
def writeSymbolicMulti (session : σ) (variables : List (UInt32 × List UInt32 × Value))
    (limits : BatchLimits := {}) : IO (σ × List (Option UInt64)) :=
  writeItems session (variables.map fun (area, lids, value) => (ItemAddress.symbolic area lids, value))
    limits

/-- The access area and LID path of each tag name, `Block.Member[index]...`, in order.
    The data-block list and the type information are read once, and each block's
    type-info id once. An unknown block or name throws before anything is read. -/
def resolveTags (session : σ) (tags : List String) : IO (σ × List (UInt32 × List UInt32)) := do
  let split (tag : String) : String × String := match tag.splitOn "." with
    | block :: rest => (block, ".".intercalate rest)
    | [] => ("", "")
  let (first, blocks) ← listDataBlocks session
  let mut session := first
  let mut roots : Array (String × UInt32 × UInt32) := #[]
  for tag in tags do
    let (block, _) := split tag
    if roots.any (·.1 == block) then continue
    let some (area, _, _) := blocks.find? (·.2.1 == block)
      | throw <| IO.userError s!"no data block {block}"
    let (next, typeId) ← typeInfoId session area
    session := next
    roots := roots.push (block, area, typeId)
  let (last, types) ← typeInformation session
  let resolved ← tags.mapM fun tag => do
    let (block, name) := split tag
    let some (_, area, typeId) := roots.find? (·.1 == block)
      | throw <| IO.userError s!"no data block {block}"
    match resolveName types typeId name with
    | .ok lids => pure (area, lids)
    | .error message => throw <| IO.userError message
  pure (last, resolved)

/-- Read several tags by name in as few requests as `limits` allow (s7commplus
    `read_tags`): per tag, its value or its PLC error. -/
def readTags (session : σ) (tags : List String) (limits : BatchLimits := {}) :
    IO (σ × List ItemResult) := do
  let (session, variables) ← resolveTags session tags
  readSymbolicMulti session variables limits

/-- Write typed values to several tags by name (s7commplus `write_tags`, with the PValue
    type given rather than taken from the tag's software datatype): per tag, `none` or
    its PLC error. -/
def writeTags (session : σ) (values : List (String × Value)) (limits : BatchLimits := {}) :
    IO (σ × List (Option UInt64)) := do
  let (session, variables) ← resolveTags session (values.map (·.1))
  writeSymbolicMulti session ((variables.zip values).map fun ((area, lids), (_, value)) =>
    (area, lids, value)) limits

end PlcSession

def Client.readItems (client : Client) (addresses : List ItemAddress) (limits : BatchLimits := {}) :
    IO (Client × List ItemResult) :=
  PlcSession.readItems client addresses limits

def Client.writeItems (client : Client) (items : List (ItemAddress × Value)) (limits : BatchLimits := {}) :
    IO (Client × List (Option UInt64)) :=
  PlcSession.writeItems client items limits

def Client.readDbMulti (client : Client) (ranges : List (UInt16 × UInt32 × UInt32))
    (limits : BatchLimits := {}) : IO (Client × List (Except UInt64 ByteArray)) :=
  PlcSession.readDbMulti client ranges limits

def Client.writeDbMulti (client : Client) (items : List (UInt16 × UInt32 × ByteArray))
    (limits : BatchLimits := {}) : IO (Client × List (Option UInt64)) :=
  PlcSession.writeDbMulti client items limits

def Client.readSymbolicMulti (client : Client) (variables : List (UInt32 × List UInt32))
    (limits : BatchLimits := {}) : IO (Client × List ItemResult) :=
  PlcSession.readSymbolicMulti client variables limits

def Client.writeSymbolicMulti (client : Client) (variables : List (UInt32 × List UInt32 × Value))
    (limits : BatchLimits := {}) : IO (Client × List (Option UInt64)) :=
  PlcSession.writeSymbolicMulti client variables limits

def Client.resolveTags (client : Client) (tags : List String) :
    IO (Client × List (UInt32 × List UInt32)) :=
  PlcSession.resolveTags client tags

def Client.readTags (client : Client) (tags : List String) (limits : BatchLimits := {}) :
    IO (Client × List ItemResult) :=
  PlcSession.readTags client tags limits

def Client.writeTags (client : Client) (values : List (String × Value)) (limits : BatchLimits := {}) :
    IO (Client × List (Option UInt64)) :=
  PlcSession.writeTags client values limits

end LeanS7CommPlus
