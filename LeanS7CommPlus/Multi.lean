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

`readBatchWith` and `writeBatchWith` take the exchange as a function, so the TLS client
shares them.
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

/-- Bytes this session's request frames add to a payload: no IntegrityId in a plain V1
    session; an IntegrityId and the HMAC in a SessionKey session. -/
def Client.frameOverhead (client : Client) : Nat :=
  requestFrameOverhead client.keyed.isSome client.keyed.isSome

def Client.readExchange (client : Client) (request : ReadRequest) : IO (Client × ReadReply) := do
  let (client, payload) ← client.step (.read request)
  let reply ← orThrow "read reply"
    (decodeWithIntegrity (client.responseIntegrity FunctionCode.getMultiVariables) decodeReadReply payload)
  pure (client, reply)

def Client.writeExchange (client : Client) (request : WriteRequest) : IO (Client × WriteReply) := do
  let (client, payload) ← client.step (.write request)
  let reply ← orThrow "write reply"
    (decodeWithIntegrity (client.responseIntegrity FunctionCode.setMultiVariables) decodeWriteReply payload)
  pure (client, reply)

/-- Read the items at `addresses`: one result per address, in order. -/
def Client.readItems (client : Client) (addresses : List ItemAddress) (limits : BatchLimits := {}) :
    IO (Client × List ItemResult) :=
  readBatchWith client Client.readExchange limits client.frameOverhead client.qualifierForm addresses

/-- Write values to items: for each, in order, `none` if the PLC accepted it, else its
    PLC error. -/
def Client.writeItems (client : Client) (items : List (ItemAddress × Value)) (limits : BatchLimits := {}) :
    IO (Client × List (Option UInt64)) :=
  writeBatchWith client Client.writeExchange limits client.frameOverhead client.qualifierForm items

/-- The bytes of a read result, as s7commplus returns them (`decode_pvalue_to_bytes`). -/
def ItemResult.bytes (result : ItemResult) : Except UInt64 ByteArray :=
  result.map Value.rawBytes

/-- Read several data-block ranges `(db, start, size)`: per range, its bytes or its PLC
    error (s7commplus `db_read_multi`). -/
def Client.readDbMulti (client : Client) (ranges : List (UInt16 × UInt32 × UInt32))
    (limits : BatchLimits := {}) : IO (Client × List (Except UInt64 ByteArray)) := do
  let (client, results) ← client.readItems
    (ranges.map fun (db, start, size) => ItemAddress.db db start size) limits
  pure (client, results.map ItemResult.bytes)

/-- Write bytes at several data-block offsets `(db, start, data)`, each as a BLOB
    (s7commplus `db_write_multi`): per item, `none` or its PLC error. -/
def Client.writeDbMulti (client : Client) (items : List (UInt16 × UInt32 × ByteArray))
    (limits : BatchLimits := {}) : IO (Client × List (Option UInt64)) :=
  client.writeItems (items.map fun (db, start, data) =>
    (ItemAddress.db db start (UInt32.ofNat data.size), .scalar (.blob 0 data))) limits

/-- Read several variables by access area and LID path (s7commplus
    `read_symbolic_multi`): per variable, its value or its PLC error. -/
def Client.readSymbolicMulti (client : Client) (variables : List (UInt32 × List UInt32))
    (limits : BatchLimits := {}) : IO (Client × List ItemResult) :=
  client.readItems (variables.map fun (area, lids) => ItemAddress.symbolic area lids) limits

/-- Write typed values to several variables by access area and LID path, as s7commplus
    `write_tags` sends them once it has the PValue type: per variable, `none` or its PLC
    error. -/
def Client.writeSymbolicMulti (client : Client) (variables : List (UInt32 × List UInt32 × Value))
    (limits : BatchLimits := {}) : IO (Client × List (Option UInt64)) :=
  client.writeItems (variables.map fun (area, lids, value) => (ItemAddress.symbolic area lids, value))
    limits

/-- The access area and LID path of each tag name, `Block.Member[index]...`, in order.
    The data-block list and the type information are read once, and each block's
    type-info id once. An unknown block or name throws before anything is read. -/
def Client.resolveTags (client : Client) (tags : List String) :
    IO (Client × List (UInt32 × List UInt32)) := do
  let split (tag : String) : String × String := match tag.splitOn "." with
    | block :: rest => (block, ".".intercalate rest)
    | [] => ("", "")
  let (client, blocks) ← client.listDataBlocks
  let mut session := client
  let mut roots : Array (String × UInt32 × UInt32) := #[]
  for tag in tags do
    let (block, _) := split tag
    if roots.any (·.1 == block) then continue
    let some (area, _, _) := blocks.find? (·.2.1 == block)
      | throw <| IO.userError s!"no data block {block}"
    let (next, typeId) ← session.typeInfoId area
    session := next
    roots := roots.push (block, area, typeId)
  let (client, types) ← session.typeInformation
  let resolved ← tags.mapM fun tag => do
    let (block, name) := split tag
    let some (_, area, typeId) := roots.find? (·.1 == block)
      | throw <| IO.userError s!"no data block {block}"
    match resolveName types typeId name with
    | .ok lids => pure (area, lids)
    | .error message => throw <| IO.userError message
  pure (client, resolved)

/-- Read several tags by name in as few requests as `limits` allow (s7commplus
    `read_tags`): per tag, its value or its PLC error. -/
def Client.readTags (client : Client) (tags : List String) (limits : BatchLimits := {}) :
    IO (Client × List ItemResult) := do
  let (client, variables) ← client.resolveTags tags
  client.readSymbolicMulti variables limits

/-- Write typed values to several tags by name (s7commplus `write_tags`, with the PValue
    type given rather than taken from the tag's software datatype): per tag, `none` or
    its PLC error. -/
def Client.writeTags (client : Client) (values : List (String × Value)) (limits : BatchLimits := {}) :
    IO (Client × List (Option UInt64)) := do
  let (client, variables) ← client.resolveTags (values.map (·.1))
  client.writeSymbolicMulti ((variables.zip values).map fun ((area, lids), (_, value)) =>
    (area, lids, value)) limits

end LeanS7CommPlus
