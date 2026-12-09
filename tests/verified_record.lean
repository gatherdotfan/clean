import Parallel

/-! A record of the versions of programs that passed the verifier (`Verified`, `leansol replay --verified-record`):

- the record holds what was added, and nothing else, as it grows;
- read back from its bytes, it is what was written; cut short, or with an entry damaged, it is what came before;
  under another header (other rules), it is empty;
- `Bank.withProgramsRecorded` registers what `Bank.withPrograms` registers (the same version, a transaction on it
  the same), for programs of the upgradeable loader deployed at slot 100 (the counter; code that does not read as
  a program; one closed) and one of the second loader (the counter): verified, and said to have passed, when the
  record does not hold it; not verified again, and not said again, when it does. What does not pass is never
  said to have. -/

def key (name : String) : ByteArray := Sha256.hash name.toUTF8

def slot : UInt64 := 1000

def deployed (id elf : ByteArray) : Sbpf.Account × Sbpf.Account :=
  let holder := key s!"{Base58.encode id} data"
  (⟨id, Sbpf.loaderId, 1141440, Fast.push32 ByteArray.empty 2 ++ holder, true⟩,
   ⟨holder, Sbpf.loaderId, 5000000000, (Wire.putU64 (Fast.push32 ByteArray.empty 3) 100).push 1 ++ key "authority" ++ elf, false⟩)

def main : IO Unit := do
  -- the record
  let mut r := Verified.Record.empty
  for i in [0:3000] do
    r := r.add (Verified.idOf (key s!"program {i}") (i.toUInt64 + 1) (i + 45))
  let mut held := 0
  for i in [0:3000] do
    if r.has (Verified.idOf (key s!"program {i}") (i.toUInt64 + 1) (i + 45)) then
      held := held + 1
  let mut others := 0
  for i in [0:3000] do
    if r.has (Verified.idOf (key s!"program {i}") (i.toUInt64 + 2) (i + 45)) then
      others := others + 1
  IO.println s!"record: 3000 added, {held} held, {r.ids.size} kept, {others} of 3000 other versions held; added again: {(r.add (Verified.idOf (key "program 0") 1 45)).ids.size} kept"
  let mut file := Verified.header
  for i in [0:10] do
    file := file ++ Verified.entry (Verified.idOf (key s!"program {i}") (i.toUInt64 + 1) (i + 45))
  let back := Verified.ofBytes file
  let cut := Verified.ofBytes (file.extract 0 (file.size - 20))
  let damaged := Verified.ofBytes (file.extract 0 (16 + 56 * 6 + 3) ++ (ByteArray.empty.push 0xAA) ++ file.extract (16 + 56 * 6 + 4) file.size)
  let otherRules := Verified.ofBytes (Wire.putU64 Verified.magic (Verified.rules + 1) ++ file.extract 16 file.size)
  IO.println s!"read back: {back.ids.size} of 10; cut short: {cut.ids.size}; the 7th damaged: {damaged.ids.size}; other rules: {otherRules.ids.size}; nothing: {(Verified.ofBytes ByteArray.empty).ids.size}"
  -- registering
  let blockhash := key "blockhash"
  let m0 : Sbpf.Machine := { Sbpf.Machine.create ⟨slot, 0, 2, 2, 0⟩ 200000 with blockhash := blockhash }
  let payer := key "payer"
  let counted := key "counted"
  let elf ← IO.FS.readBinFile "tests/programs/counter.so"
  let counter := key "counter"
  let bad := key "bad"
  let closed := key "closed"
  let old := key "old counter"
  let (counterProgram, counterHolder) := deployed counter elf
  let (badProgram, badHolder) := deployed bad "\x7fELF, but not one".toUTF8
  let (closedProgram, closedHolder0) := deployed closed ByteArray.empty
  let closedHolder : Sbpf.Account := { closedHolder0 with data := ByteArray.empty, lamports := 1 }
  let oldProgram : Sbpf.Account := ⟨old, Sbpf.loaderV2, 1141440, elf, true⟩
  let cases : Array (String × ByteArray × Array Sbpf.Account) :=
    #[("the counter", counter, #[counterProgram, counterHolder]), ("code that is not a program", bad, #[badProgram, badHolder]),
      ("one closed", closed, #[closedProgram, closedHolder]), ("the counter, of the second loader", old, #[oldProgram])]
  for c in cases do
    let (name, id, accounts) := c
    let bank : Bank.Bank := ⟨m0, accounts, blockhash, 5000⟩
    let read := (bank.withPrograms #[id] false).machine
    let (first, passed) := bank.withProgramsRecorded #[id] false Verified.Record.empty
    let mut recorded := Verified.Record.empty
    for p in passed do
      recorded := recorded.add p
    let (again, passedAgain) := bank.withProgramsRecorded #[id] false recorded
    let v := Parallel.versionOf read id
    IO.println s!"{name}: the version as withPrograms registers it: {Parallel.versionOf first.machine id == v}, recorded: {Parallel.versionOf again.machine id == v}; said to pass: {passed.size}, then {passedAgain.size}"
    -- (a transaction calling it, on each)
    let ix : Tx.Instruction := ⟨id, #[⟨counted, false, true⟩], ByteArray.empty.push 1⟩
    let tx := Tx.sign (Tx.compile payer #[ix] blockhash) #[]
    let own0 : Array Sbpf.Account := #[⟨payer, Sbpf.systemProgram, 1000000000, ByteArray.empty, false⟩,
      ⟨counted, id, 10000000, Sbpf.zeros ByteArray.empty 8, false⟩]
    let mut own := own0
    for a in accounts do
      own := own.push a
    let plain := (⟨read, own, blockhash, 5000⟩ : Bank.Bank).process tx false
    let onRecorded := (⟨again.machine, own, blockhash, 5000⟩ : Bank.Bank).process tx false
    let same := Parallel.answer plain own == Parallel.answer onRecorded own && plain.error == onRecorded.error && plain.units == onRecorded.units
    IO.println s!"  a transaction calling it: {if plain.error == "" then "ran" else plain.error}, {plain.units} units; the same when recorded: {same}"
