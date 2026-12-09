import LeanS7CommPlus

/-!
A command-line client for the integration tests:

    lean-s7commplus-cli HOST PORT read DB START SIZE    prints the bytes as hex
    lean-s7commplus-cli HOST PORT write DB START HEX
    lean-s7commplus-cli HOST PORT browse                prints "number name" per data block
    lean-s7commplus-cli HOST PORT read-lids AREA LID... prints the datatype and the value's bytes
    lean-s7commplus-cli HOST PORT type-of AREA          prints the type-info id of an access area
    lean-s7commplus-cli HOST PORT type-info             prints every type object and its members
    lean-s7commplus-cli HOST PORT symbols               prints every tag of every data block
    lean-s7commplus-cli HOST PORT read-tag BLOCK.TAG    prints a tag's datatype and bytes

`read-lids` reads one variable by its access area and LID path (decimal or `0x` hex), as
s7commplus's `browse()` gives them in `access_sequence`: a data block's area is
`0x8A0E0000` plus its number; I, Q and M are 80, 81 and 82.

With `--sessionkey` first, the client opens a V1 SessionKey session. With
`--test-key2 HEX` instead, it does the same but uses that key2 rather than a random one,
so that the session key matches the one the emulator is configured with; everything
else in the blob is drawn at random. `--password PW` after either legitimates the
session with that password, and `--renew` renews the session key once after connecting.
`--emulator` says the peer is the s7commplus emulator: its keyed replies carry their
IntegrityIds where `responseIntegrity .emulator` says, not where a controller of the same
key family puts them.
-/

open LeanS7 LeanS7CommPlus

def hexValue (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c.toLower ∧ c.toLower ≤ 'f' then some (c.toLower.toNat - 'a'.toNat + 10)
  else none

def parseHex (text : String) : Option ByteArray := do
  let rec go : List Char → Option (List UInt8)
    | [] => some []
    | high :: low :: rest => do
      let h ← hexValue high
      let l ← hexValue low
      pure (UInt8.ofNat (h * 16 + l) :: (← go rest))
    | _ => none
  pure (← go text.toList).toByteArray

def toHex (data : ByteArray) : String :=
  String.join (data.toList.map fun byte =>
    let digits := Nat.toDigits 16 byte.toNat
    String.ofList (if digits.length == 1 then '0' :: digits else digits))

def usage : String :=
  "usage: lean-s7commplus-cli [--emulator] [--sessionkey | --test-key2 HEX] [--password PW] [--renew] HOST PORT (read DB START SIZE | write DB START HEX | browse | read-lids AREA LID... | type-of AREA | type-info | symbols | read-tag BLOCK.TAG)"

/-- A decimal or `0x`-prefixed hexadecimal number. -/
def parseNumber (text : String) : Option Nat :=
  if text.startsWith "0x" || text.startsWith "0X" then
    match text.toList.drop 2 with
    | [] => none
    | digits => digits.foldlM (fun acc c => (acc * 16 + ·) <$> hexValue c) 0
  else text.toNat?

def run (args : List String) : IO UInt32 := do
  -- `--emulator`: the peer is the s7commplus emulator, which places keyed write replies'
  -- IntegrityIds differently from a real controller (see `responseIntegrity`).
  let emulator := args.contains "--emulator"
  let args := args.filter (· != "--emulator")
  let (mode, args) : Option (Option ByteArray) × List String := match args with
    | "--sessionkey" :: rest => (some none, rest)
    | "--test-key2" :: hex :: rest => (some (parseHex hex), rest)
    | _ => (none, args)
  let (password, args) : Option String × List String := match args with
    | "--password" :: password :: rest => (some password, rest)
    | _ => (none, args)
  let (renew, args) := match args with
    | "--renew" :: rest => (true, rest)
    | _ => (false, args)
  match args with
  | host :: portText :: command => do
    let some port := portText.toNat? | IO.eprintln usage; return 2
    let client ← match mode with
      | some testKey2 => Client.connectSessionKey host (UInt16.ofNat port) testKey2 password
      | none => Client.connect host (UInt16.ofNat port)
    let client := if emulator then { client with peer := .emulator } else client
    let client ← if renew then client.renewSessionKey (mode.bind id) else pure client
    match command with
    | ["read", db, start, size] =>
      let (some db, some start, some size) := (db.toNat?, start.toNat?, size.toNat?)
        | IO.eprintln usage; return 2
      let (client, data) ← client.readDb (UInt16.ofNat db) (UInt32.ofNat start) (UInt32.ofNat size)
      IO.println (toHex data)
      client.close
    | ["write", db, start, hex] =>
      let (some db, some start, some data) := (db.toNat?, start.toNat?, parseHex hex)
        | IO.eprintln usage; return 2
      let client ← client.writeDb (UInt16.ofNat db) (UInt32.ofNat start) data
      client.close
    | "read-lids" :: area :: lids@(_ :: _) =>
      let (some area, some lids) := (parseNumber area, lids.mapM parseNumber)
        | IO.eprintln usage; return 2
      if area ≥ 2 ^ 32 || lids.any (· ≥ 2 ^ 32) then IO.eprintln usage; return 2
      let (client, value) ← client.readSymbolic (UInt32.ofNat area) (lids.map UInt32.ofNat)
      IO.println s!"0x{toHex (bytes #[value.datatype])} {toHex value.rawBytes}"
      client.close
    | ["type-of", area] =>
      let some area := parseNumber area | IO.eprintln usage; return 2
      if area ≥ 2 ^ 32 then IO.eprintln usage; return 2
      let (client, id) ← client.typeInfoId (UInt32.ofNat area)
      IO.println s!"{id}"
      client.close
    | ["type-info"] =>
      let (client, objects) ← client.typeInformation
      for object in objects do
        IO.println s!"type {object.relationId}"
        for (element, name) in object.vartypes.zip (object.varnames ++
            List.replicate (object.vartypes.length - object.varnames.length) ByteArray.empty) do
          IO.println s!"  {element.lid} {element.softdatatype} {element.kind} {nameText name}"
      client.close
    | ["symbols"] =>
      let (client, all) ← client.allLeaves
      for (_, area, leaf) in all do
        IO.println s!"{leaf.name} {accessSequence area leaf.lids} {leaf.softdatatype}"
      client.close
    | ["read-tag", tag] =>
      let (client, value) ← client.readTag tag
      IO.println s!"0x{toHex (bytes #[value.datatype])} {toHex value.rawBytes}"
      client.close
    | ["browse"] =>
      let (client, blocks) ← client.listDataBlocks
      for (_, name, number) in blocks do
        IO.println s!"{number} {name}"
      client.close
    | _ => IO.eprintln usage; return 2
    return 0
  | _ => IO.eprintln usage; return 2

def main (args : List String) : IO UInt32 := do
  try run args
  catch error =>
    IO.eprintln s!"error: {error}"
    return 1
