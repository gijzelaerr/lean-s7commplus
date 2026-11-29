import LeanS7CommPlusTls

/-!
    lean-s7commplus-tls-cli (--pin SHA256HEX | --insecure) HOST PORT
        (read DB START SIZE | write DB START HEX | browse)

Opens an S7CommPlus session over TLS. `read` prints the bytes as hex, `write` writes hex
bytes, `browse` prints "number name" per data block. `--pin` checks the PLC
certificate's SHA-256 fingerprint; `--insecure` accepts any certificate and says so.
-/

open LeanS7CommPlus LeanS7CommPlus.Tls

def hexValue (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c.toLower ∧ c.toLower ≤ 'f' then some (c.toLower.toNat - 'a'.toNat + 10)
  else none

def parseHex (text : String) : Option ByteArray := do
  let chars := (text.toList.filter (fun c => c != ':')).toArray
  if chars.size % 2 != 0 then none
  let mut out := ByteArray.empty
  for i in [0:chars.size / 2] do
    out := out.push (UInt8.ofNat ((← hexValue chars[2*i]!) * 16 + (← hexValue chars[2*i+1]!)))
  pure out

def toHex (data : ByteArray) : String :=
  let digits := "0123456789abcdef".toList
  String.join (data.toList.map fun b => String.ofList [digits[(b / 16).toNat]!, digits[(b % 16).toNat]!])

def usage : String :=
  "usage: lean-s7commplus-tls-cli (--pin SHA256HEX | --insecure) HOST PORT " ++
    "(read DB START SIZE | write DB START HEX | browse)"

inductive Command where
  | read (db start size : Nat)
  | write (db start : Nat) (data : ByteArray)
  | browse

def parseCommand : List String → Option Command
  | ["read", db, start, size] => do pure (.read (← db.toNat?) (← start.toNat?) (← size.toNat?))
  | ["write", db, start, hex] => do pure (.write (← db.toNat?) (← start.toNat?) (← parseHex hex))
  | ["browse"] => some .browse
  | _ => none

def run (check : CertificateCheck) (host : String) (port : Nat) (command : Command) : IO UInt32 := do
  try
    let (client, description) ← TlsClient.connect host (UInt16.ofNat port) check
    IO.eprintln s!"connected over {description}"
    let client ← match command with
      | .read db start size => do
        let (client, data) ← client.readDb (UInt16.ofNat db) (UInt32.ofNat start) (UInt32.ofNat size)
        IO.println (toHex data)
        pure client
      | .write db start data => client.writeDb (UInt16.ofNat db) (UInt32.ofNat start) data
      | .browse => do
        let (client, blocks) ← client.listDataBlocks
        for (_, name, number) in blocks do IO.println s!"{number} {name}"
        pure client
    client.close
    return 0
  catch error =>
    IO.eprintln s!"error: {error}"
    return 1

def main (args : List String) : IO UInt32 := do
  let parsed : Option (CertificateCheck × List String) := match args with
    | "--pin" :: hex :: rest =>
      (parseHex hex).bind fun fingerprint =>
        if fingerprint.size == 32 then some (.pin fingerprint, rest) else none
    | "--insecure" :: rest => some (.insecure, rest)
    | _ => none
  let some (check, rest) := parsed | do IO.eprintln usage; return 2
  if let .insecure := check then IO.eprintln "warning: --insecure accepts any certificate"
  match rest with
  | host :: portText :: commandArgs =>
    match portText.toNat?, parseCommand commandArgs with
    | some port, some command => run check host port command
    | _, _ => do IO.eprintln usage; return 2
  | _ => do IO.eprintln usage; return 2
