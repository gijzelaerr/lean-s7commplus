import LeanS7CommPlusTls

/-!
    lean-s7commplus-tls-cli [--emulator] (--pin SHA256HEX | --insecure) [--password PW [--user NAME]]
        HOST PORT (read DB START SIZE | write DB START HEX | browse |
                   read-multi DB:START:SIZE... | write-multi DB:START:HEX...)

Opens an S7CommPlus session over TLS. `read` prints the bytes as hex, `write` writes hex
bytes, `browse` prints "number name" per data block. `read-multi` and `write-multi` read
or write several ranges in as few requests as s7commplus's limits allow (50 items, 900
bytes) and print one line per item: the bytes as hex or `ok`, or `error CODE`. `--pin` checks the PLC
certificate's SHA-256 fingerprint; `--insecure` accepts any certificate and says so.
`--password` legitimates the session after it opens, in the exchange the firmware
expects; `--user` adds a user name (user management) to the new exchange, which the
legacy one has no field for. `--emulator` says the peer is the s7commplus emulator, whose
reply IntegrityIds are its own counter's value and are not checked (`tlsReplyIntegrityId`).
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
  "usage: lean-s7commplus-tls-cli [--emulator] (--pin SHA256HEX | --insecure) [--password PW [--user NAME]] " ++
    "HOST PORT (read DB START SIZE | write DB START HEX | browse | read-multi DB:START:SIZE... | " ++
    "write-multi DB:START:HEX...)"

inductive Command where
  | read (db start size : Nat)
  | write (db start : Nat) (data : ByteArray)
  | browse
  | readMulti (ranges : List (UInt16 × UInt32 × UInt32))
  | writeMulti (items : List (UInt16 × UInt32 × ByteArray))

/-- `DB:START:REST` with REST parsed by `rest`. -/
def parseItem (rest : String → Option α) (text : String) : Option (UInt16 × UInt32 × α) :=
  match text.splitOn ":" with
  | [db, start, tail] => do
    let (db, start, tail) ← (← db.toNat?, ← start.toNat?, ← rest tail)
    if db < 2 ^ 16 && start < 2 ^ 32 then some (UInt16.ofNat db, UInt32.ofNat start, tail) else none
  | _ => none

def parseCommand : List String → Option Command
  | ["read", db, start, size] => do pure (.read (← db.toNat?) (← start.toNat?) (← size.toNat?))
  | ["write", db, start, hex] => do pure (.write (← db.toNat?) (← start.toNat?) (← parseHex hex))
  | ["browse"] => some .browse
  | "read-multi" :: ranges@(_ :: _) =>
    (ranges.mapM (parseItem fun size => size.toNat?.bind fun size =>
      if size < 2 ^ 32 then some (UInt32.ofNat size) else none)).map .readMulti
  | "write-multi" :: items@(_ :: _) => (items.mapM (parseItem parseHex)).map .writeMulti
  | _ => none

/-- The credentials after the certificate check: `--password PW` and `--user NAME`, in
    either order, each at most once. -/
def parseCredentials : List String → Option String → Option String →
    Option (Option String × Option String × List String)
  | "--password" :: value :: rest, none, user => parseCredentials rest (some value) user
  | "--user" :: value :: rest, password, none => parseCredentials rest password (some value)
  | "--password" :: _, _, _ => none
  | "--user" :: _, _, _ => none
  | rest, password, user => some (password, user, rest)

def run (check : CertificateCheck) (password : Option String) (user : String) (host : String) (port : Nat)
    (command : Command) (peer : PeerProfile := .controller) : IO UInt32 := do
  try
    let (client, description, report) ← TlsClient.connect host (UInt16.ofNat port) check (password := password)
      (user := user) (peer := peer)
    IO.eprintln s!"connected over {description}"
    if password.isSome then
      match report with
      | some report =>
        IO.eprintln s!"legitimated ({report.mode.name}), protection level {report.before} -> {report.after}"
        if report.mode == .legacy && !user.isEmpty then
          IO.eprintln "warning: the legacy legitimation has no user name; --user was not sent"
      | none =>
        if password == some "" then IO.eprintln "warning: the password is empty; not legitimated"
        else IO.eprintln s!"not legitimated: the PLC grants full access (protection level {client.protectionLevel.getD 0})"
    let client ← match command with
      | .read db start size => do
        let (client, data) ← client.readDb (UInt16.ofNat db) (UInt32.ofNat start) (UInt32.ofNat size)
        IO.println (toHex data)
        pure client
      | .write db start data => client.writeDb (UInt16.ofNat db) (UInt32.ofNat start) data
      | .readMulti ranges => do
        let (client, results) ← client.readDbMulti ranges
        for result in results do
          IO.println (match result with
            | .ok data => toHex data
            | .error code => s!"error {code}")
        pure client
      | .writeMulti items => do
        let (client, errors) ← client.writeDbMulti items
        for error in errors do
          IO.println (match error with
            | none => "ok"
            | some code => s!"error {code}")
        pure client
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
  let peer : PeerProfile := if args.contains "--emulator" then .emulator else .controller
  let args := args.filter (· != "--emulator")
  let parsed : Option (CertificateCheck × List String) := match args with
    | "--pin" :: hex :: rest =>
      (parseHex hex).bind fun fingerprint =>
        if fingerprint.size == 32 then some (.pin fingerprint, rest) else none
    | "--insecure" :: rest => some (.insecure, rest)
    | _ => none
  let some (check, rest) := parsed | do IO.eprintln usage; return 2
  let some (password, user, rest) := parseCredentials rest none none | do IO.eprintln usage; return 2
  if user.isSome && password.isNone then
    IO.eprintln "--user needs --password"
    return 2
  if let .insecure := check then IO.eprintln "warning: --insecure accepts any certificate"
  match rest with
  | host :: portText :: commandArgs =>
    match portText.toNat?, parseCommand commandArgs with
    | some port, some command => run check password (user.getD "") host port command peer
    | _, _ => do IO.eprintln usage; return 2
  | _ => do IO.eprintln usage; return 2
