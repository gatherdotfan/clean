import Sys
import Fmt
import Solana.Bank
import Encoding.Hex

/-!
# leansol run

Executes an on-chain program locally: load an sBPF `.so`, hand it accounts
and instruction data, and report what it returned, what it logged, how many
compute units it used and how it changed the accounts. Nothing is sent to
any network.
-/

namespace RunProgram

def usage : String :=
  "leansol run — execute a Solana program (sBPF v0) locally\n" ++
  "\n" ++
  "usage: leansol run PROGRAM.so [options]\n" ++
  "  --data HEX          instruction data (default: none)\n" ++
  "  --account SPEC      an account, in order; repeatable. SPEC is\n" ++
  "                        KEY:OWNER:LAMPORTS:DATAHEX[:FLAGS]\n" ++
  "                      KEY and OWNER are Base58 addresses, or `program` (the program being run),\n" ++
  "                      `system`, or any other word, which becomes a stand-in address.\n" ++
  "                      FLAGS: s = signer, w = writable.\n" ++
  "                      A SPEC that is only a KEY names a loaded program or runtime builtin as an account.\n" ++
  "  --program KEY=FILE  another program this one may call, loaded under address KEY; repeatable\n" ++
  "  --program-id ADDR   the address of the program being run (default: a stand-in)\n" ++
  "  --slot N            the slot the Clock sysvar reports (default 0)\n" ++
  "  --budget N          compute-unit limit (default 200000)\n" ++
  "  --full              print account data in full, so it can be fed to the next run\n" ++
  "\n" ++
  "example: a counter account holding 999, incremented once\n" ++
  "  leansol run counter.so --data 01 --account counter:program:1000000:e703000000000000:w\n"

/-- An address given on the command line. -/
def address (text : String) (programId : ByteArray) : ByteArray :=
  if text == "program" then programId
  else if text == "system" then Sbpf.zeros ByteArray.empty 32
  else
    let b := Base58.decode text
    if b.size == 32 then b else Sha256.hash text.toUTF8

def split (s : String) (sep : UInt8) : Array String := Id.run do
  let b := s.toUTF8
  let mut parts : Array String := Array.emptyWithCapacity 6
  let mut start := 0
  for h : i in [0:b.size] do
    if b[i] == sep then
      parts := parts.push (String.fromUTF8! (b.extract start i))
      start := i + 1
  return parts.push (String.fromUTF8! (b.extract start b.size))

def isHex (s : String) : Bool := Id.run do
  let b := s.toUTF8
  if b.size % 2 != 0 then
    return false
  for c in b do
    let ok := (c >= 48 && c <= 57) || (c >= 97 && c <= 102) || (c >= 65 && c <= 70)
    if !ok then
      return false
  return true

/-- A decimal number that fits in 64 bits, or `none`. -/
def number (s : String) : Option UInt64 := Id.run do
  let b := s.toUTF8
  if b.size == 0 then
    return none
  let mut v : UInt64 := 0
  for c in b do
    if c < 48 || c > 57 then
      return none
    let digit := (c - 48).toUInt64
    if v > (0xFFFFFFFFFFFFFFFF - digit) / 10 then
      return none
    v := v * 10 + digit
  return some v

def fail (msg : String) : IO Unit := do
  IO.eprintln s!"leansol run: {msg}"
  Sys.exit 2

/-- The command line (0 is the program's name). -/
def args : IO (Array String) := do
  let mut out : Array String := Array.emptyWithCapacity 16
  for i in [0:(← Sys.argc)] do
    out := out.push (← Sys.arg i)
  return out

/-- The `i`th of `parts` (of the command line, of an option's value), or "" if there are fewer. -/
def part (parts : Array String) (i : Nat) : String := if h : i < parts.size then parts[i] else ""

/-- Up to 48 bytes of data as hex, with the total length when there is more. -/
def preview (data : ByteArray) : String :=
  if data.size == 0 then "(no data)"
  else if data.size <= 48 then Hex.encode data
  else s!"{Hex.encode (data.extract 0 48)}… ({data.size} bytes)"

/-- Use the transaction simulator's names for returned program errors. -/
def outcome (st : Sbpf.State) : String :=
  if st.status == Sbpf.programFailed then Bank.programError st.r0 else Sbpf.outcome st

def main : IO Unit := do
  let args ← args
  if args.size < 3 then
    IO.print usage
    return
  let path := part args 2
  if path == "--help" || path == "-h" then
    IO.print usage
    return
  let mut data := ByteArray.empty
  let mut specs : Array String := Array.emptyWithCapacity 4
  let mut others : Array String := Array.emptyWithCapacity 2
  let mut programName := "program-under-test"
  let mut slot : UInt64 := 0
  let mut budget : UInt64 := 200000
  let mut full := false
  let mut i := 3
  while i < args.size do
    let a := part args i
    if a == "--full" then
      full := true
      i := i + 1
    else
      if i + 1 >= args.size then
        fail s!"{a} needs a value"
        return
      let v := part args (i + 1)
      if a == "--data" then
        if !(isHex v) then
          fail "--data expects hexadecimal bytes"
        data := Hex.decode v
      else if a == "--account" then
        specs := specs.push v
      else if a == "--program" then
        others := others.push v
      else if a == "--program-id" then
        programName := v
      else if a == "--slot" || a == "--budget" then
        match number v with
        | none => fail s!"{a} expects a number"
        | some n =>
          if a == "--slot" then
            slot := n
          else
            budget := n
      else
        fail s!"unknown option {a}"
      i := i + 2

  let programId := address programName ByteArray.empty
  let bank := Bank.create ⟨slot, 0, 0, 0, 0⟩
  let base := { bank.machine with budget := budget }
  if programId.size != 32 || base.isBuiltin programId then
    fail s!"--program-id {programName} must name an address available for the supplied program"
    return
  let elf ← Sys.readFile path 0x1000000
  if elf.size == 0 then
    fail s!"cannot read {path}"
  let size := elf.size
  let program := Sbpf.load elf
  if program.error != "" then
    fail s!"{path}: {program.error}"
  let count := program.count
  let mut machine := base.add programId program
  for spec in others do
    let f := split spec 61
    if f.size != 2 then
      fail s!"--program expects KEY=FILE, got '{spec}'"
      return
    let key := address (part f 0) programId
    if machine.isBuiltin key || machine.find key < machine.programs.size then
      fail s!"--program address {part f 0} is already registered"
      return
    let bytes ← Sys.readFile (part f 1) 0x1000000
    if bytes.size == 0 then
      fail s!"cannot read {part f 1}"
    let other := Sbpf.load bytes
    if other.error != "" then
      fail s!"{part f 1}: {other.error}"
    machine := machine.add key other

  let mut accounts : Array Sbpf.Account := Array.emptyWithCapacity 4
  let mut metas : Array Sbpf.Meta := Array.emptyWithCapacity 4
  let mut names : Array String := Array.emptyWithCapacity 4
  for spec in specs do
    let f := split spec 58
    let key := address (part f 0) programId
    let mut signer := false
    let mut writable := false
    if f.size == 1 then
      -- a program passed as an account
      if base.isBuiltin key then
        accounts := accounts.push (bank.get key)
      else if machine.find key < machine.programs.size then
        accounts := accounts.push (Sbpf.programAccount key)
      else
        fail s!"account '{spec}' must name a loaded program or runtime builtin"
        return
    else
      if f.size < 4 || f.size > 5 then
        fail s!"account '{spec}' should be KEY:OWNER:LAMPORTS:DATAHEX[:FLAGS]"
        return
      if !(isHex (part f 3)) then
        fail s!"account '{spec}': the data is not hexadecimal"
      let flags := (part f 4).toUTF8
      for c in flags do
        if c == 115 then
          signer := true
        else if c == 119 then
          writable := true
        else
          fail s!"account '{spec}': flags are s (signer) and w (writable)"
      match number (part f 2) with
      | none => fail s!"account '{spec}': lamports is not a number"
      | some lamports => accounts := accounts.push ⟨key, address (part f 1) programId, lamports, Hex.decode (part f 3), false⟩
    -- the same account may be listed twice; later mentions refer to the first
    let existing := Sbpf.findAccount accounts key
    if existing + 1 != accounts.size then
      accounts := accounts.pop
    metas := metas.push ⟨existing, signer, writable⟩
    names := names.push (part f 0)

  let before := accounts
  let st := Sbpf.process machine accounts programId metas data
  IO.println s!"program   {path} · {Fmt.thousands size.toUInt64} bytes · {Fmt.thousands count.toUInt64} instructions"
  IO.println s!"result    {outcome st}"
  IO.println s!"units     {Fmt.thousands st.units} of {Fmt.thousands budget}"
  for line in st.logs do
    IO.println s!"log       {line}"
  for h : k in [0:metas.size] do
    let j := (metas[k]'h.upper).index
    -- (an index is of an account, and a name was kept with each: tested so that it shows)
    if h2 : !(Sbpf.isRepeat metas k) ∧ j < before.size ∧ j < st.accounts.size ∧ k < names.size then
      let was := before[j]'(by omega)
      let now := st.accounts[j]'(by omega)
      if !now.executable then
        let changed := now.lamports != was.lamports || now.data != was.data || now.owner != was.owner
        IO.println s!"account   {Fmt.padRight (names[k]'(by omega)) 12} lamports {Fmt.padLeft (Fmt.thousands now.lamports) 14}   data {if full then Hex.encode now.data else preview now.data}{if changed then "   (changed)" else ""}"
  if st.status != 0 then
    Sys.exit 1

end RunProgram
