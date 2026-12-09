import Sys
import Fmt
import Solana.Bank
import Encoding.Hex
import RunProgram

/-!
`leansol tx`: apply a signed transaction to a set of accounts, locally.

Takes a transaction as wallets and RPC nodes pass it around (Base64), the
accounts it touches as they are before it, and the programs it calls. Checks
the signatures, charges the fee, runs every instruction, and prints what a
block explorer would show: result, fee, compute units, logs, and how each
account changed. Nothing is sent anywhere.
-/

namespace RunTx

def usage : String :=
  "leansol tx — apply a signed transaction to accounts, locally\n" ++
  "\n" ++
  "usage: leansol tx TRANSACTION [options]\n" ++
  "  TRANSACTION         the signed transaction, Base64 (legacy, version 0 or v1)\n" ++
  "  --account SPEC      an account as it is before the transaction; repeatable. SPEC is\n" ++
  "                        ADDRESS:OWNER:LAMPORTS:DATAHEX\n" ++
  "                      ADDRESS and OWNER are Base58 addresses; OWNER may be `system`.\n" ++
  "                      Accounts not given are empty. Sysvars and built-in programs are provided.\n" ++
  "  --program ADDR=FILE a program (an sBPF .so file) deployed at ADDR; repeatable. It is deployed through\n" ++
  "                        the upgradeable loader, in slot 0, with no upgrade authority: its program data\n" ++
  "                        account is at the address derived from ADDR\n" ++
  "  --programs DIR      a directory of programs named ADDRESS.so; those the transaction names are loaded\n" ++
  "                      (the repository's programs/ holds the stake, config and address table programs)\n" ++
  "  --slot N            the slot the Clock sysvar reports (default 0)\n" ++
  "  --no-verify         do not check the signatures\n" ++
  "  --full              print account data in full\n" ++
  "\n" ++
  "The fee is 5,000 lamports per signature plus any priority fee the transaction sets.\n" ++
  "The blockhash is not checked: any transaction can be replayed against any accounts.\n" ++
  "A RecentBlockhashes sysvar account given with --account sets the current blockhash and fee rate, which\n" ++
  "the nonce instructions store: those of its first entry, the newest. Without one there is none, and\n" ++
  "initializing or advancing a nonce fails.\n"

def short (key : ByteArray) : String :=
  let text := Base58.encode key
  Fmt.padRight text 44

/-- What a transaction names: its signature, its fee payer and its instructions. -/
def describe (tx : Tx.Transaction) : IO Unit := do
  let msg := tx.message
  if h : 0 < tx.signatures.size ∧ 0 < msg.keys.size then
    IO.println s!"transaction  {Base58.encode (tx.signatures[0]'h.left)}"
    IO.println s!"             {if msg.v1 then "v1" else if msg.versioned then "version 0" else "legacy"} · {tx.signatures.size} signature{if tx.signatures.size == 1 then "" else "s"} · {msg.keys.size} accounts{if msg.lookups.size != 0 then s!" + {msg.lookups.size} address table" else ""}"
    IO.println s!"fee payer    {Base58.encode (msg.keys[0]'h.right)}"
  for h : k in [0:msg.instructions.size] do
    let ix := msg.instructions[k]
    let program := if h2 : ix.program < msg.keys.size then Base58.encode msg.keys[ix.program] else "(from an address table)"
    IO.println s!"instruction  {k}: {program} · {ix.accounts.size} accounts · {ix.data.size} bytes"

def main : IO Unit := do
  let args ← RunProgram.args
  if args.size < 3 then
    IO.print usage
    return
  let encoded := RunProgram.part args 2
  if encoded == "--help" || encoded == "-h" then
    IO.print usage
    return
  let mut specs : Array String := Array.emptyWithCapacity 4
  let mut programs : Array String := Array.emptyWithCapacity 2
  let mut directory := ""
  let mut slot : UInt64 := 0
  let mut verify := true
  let mut full := false
  let mut i := 3
  while i < args.size do
    let a := RunProgram.part args i
    if a == "--full" || a == "--no-verify" then
      if a == "--full" then
        full := true
      else
        verify := false
      i := i + 1
    else
      if i + 1 >= args.size then
        RunProgram.fail s!"{a} needs a value"
        return
      let v := RunProgram.part args (i + 1)
      if a == "--account" then
        specs := specs.push v
      else if a == "--program" then
        programs := programs.push v
      else if a == "--programs" then
        directory := v
      else if a == "--slot" then
        match RunProgram.number v with
        | none => RunProgram.fail "--slot expects a number"
        | some n => slot := n
      else
        RunProgram.fail s!"unknown option {a}"
      i := i + 2

  let tx := Tx.parse (Base64.decode encoded)
  if tx.error != "" then
    RunProgram.fail s!"not a transaction: {if (Base64.decode encoded).size == 0 then "it is not Base64" else tx.error}"
  let msg := tx.message
  let mut bank := Bank.create ⟨slot, 0, 0, 0, 0⟩
  for spec in programs do
    let f := RunProgram.split spec 61
    if f.size != 2 || (Base58.decode (RunProgram.part f 0)).size != 32 then
      RunProgram.fail s!"--program expects ADDRESS=FILE, got '{spec}'"
      return
    let bytes ← Sys.readFile (RunProgram.part f 1) 0x1000000
    if bytes.size == 0 then
      RunProgram.fail s!"cannot read {RunProgram.part f 1}"
    let program := Sbpf.load bytes
    if program.error != "" then
      RunProgram.fail s!"{RunProgram.part f 1}: {program.error}"
    bank := bank.deploy (Base58.decode (RunProgram.part f 0)) bytes program
  if directory != "" then
    -- every program a transaction can reach is among its accounts
    for key in msg.keys do
      if !(Bank.hasProgram bank key) then
        let bytes ← Sys.readFile s!"{directory}/{Base58.encode key}.so" 0x1000000
        if bytes.size != 0 then
          let program := Sbpf.load bytes
          if program.error != "" then
            RunProgram.fail s!"{directory}/{Base58.encode key}.so: {program.error}"
          bank := bank.deploy key bytes program
  for spec in specs do
    let f := RunProgram.split spec 58
    if f.size != 4 then
      RunProgram.fail s!"account '{spec}' should be ADDRESS:OWNER:LAMPORTS:DATAHEX"
      return
    let address := Base58.decode (RunProgram.part f 0)
    let owner := if RunProgram.part f 1 == "system" then Sbpf.systemProgram else Base58.decode (RunProgram.part f 1)
    if address.size != 32 || owner.size != 32 then
      RunProgram.fail s!"account '{spec}': the address and the owner must be Base58 addresses"
    if !(RunProgram.isHex (RunProgram.part f 3)) then
      RunProgram.fail s!"account '{spec}': the data is not hexadecimal"
    match RunProgram.number (RunProgram.part f 2) with
    | none => RunProgram.fail s!"account '{spec}': lamports is not a number"
    | some lamports => bank := bank.set ⟨address, owner, lamports, Hex.decode (RunProgram.part f 3), false⟩
  -- The current blockhash, which a nonce stores, and the fee rate registered with it, as a RecentBlockhashes
  -- account given says: its first entry (Agave lists them newest first). Only the nonce instructions read
  -- them; the bank's own blockhash stays unset, so that the transaction's is not checked.
  let recent := bank.get Bank.recentBlockhashesSysvar
  if recent.data.size >= 48 && Wire.u64 recent.data 0 != 0 then
    let m := { bank.machine with blockhash := recent.data.extract 8 40 }
    bank := { bank with machine := { m with lamportsPerSignature := Wire.u64 recent.data 40 } }

  if tx.signatures.size == 0 || msg.keys.size == 0 then
    RunProgram.fail "not a transaction: it has no signature or names no account"
    return
  describe tx
  let r := bank.process tx verify
  IO.println s!"result       {if r.error == "" then "success" else r.error}"
  IO.println s!"fee          {Fmt.thousands r.fee} lamports{if r.charged then "" else " (not charged: the transaction was refused before it could run)"}"
  if r.charged then
    IO.println s!"units        {Fmt.thousands r.units} of {Fmt.thousands r.limit}"
  -- the programs that ran, in order, those that programs called indented under them, and the units each took
  -- (the programs it called included). The logs below are what the programs wrote, without the lines Agave
  -- writes around each call.
  for f in r.frames do
    IO.println s!"call         {Fmt.spaces (2 * (f.depth - 1))}{Base58.encode f.program} [{f.depth}] · {Fmt.thousands f.units} units"
  for line in r.logs do
    IO.println s!"log          {line}"
  -- every account it named, those taken from address tables included
  for key in r.keys do
    let was := bank.get key
    let now := r.bank.get key
    if was.lamports != now.lamports || was.data != now.data || was.owner != now.owner then
      let change := if was.lamports == 0 then "created" else if now.lamports == 0 then "closed" else "changed"
      IO.println s!"account      {short key} {Fmt.padLeft (Fmt.thousands was.lamports) 14} → {Fmt.padLeft (Fmt.thousands now.lamports) 14} lamports   ({change})"
      if now.data.size != 0 || was.data.size != 0 then
        IO.println s!"             data {if full then Hex.encode now.data else RunProgram.preview now.data}"
      if was.owner != now.owner && now.lamports != 0 then
        IO.println s!"             owner {Base58.encode now.owner}"
  if r.error != "" then
    Sys.exit 1

end RunTx
