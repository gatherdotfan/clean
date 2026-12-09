import Parallel

/-! An executor whose workers run its transactions need not read, parse nor verify their programs itself
(`leansol replay --main-program-stubs`): it registers each only as far as its version (`Bank.withProgramStubs`,
`Sbpf.Program.deferred`), which is all it tells its workers' code apart by (`Parallel.versionOf`); the workers
read and verify the code they are sent themselves. Here, of programs of the upgradeable loader deployed at slot
100: one that verifies (the counter), one whose code does not (made up), and one closed (its program data
account left with nothing):

- the version registered as a stub is the one `Bank.withPrograms` registers, but for the one that does not verify
  (no slot to be called from, there; the slot after it was deployed, here: still one version for one code);
- a stub counts as registered (`Bank.hasProgram`), as a stub (`Bank.isStub`);
- a transaction run here on a machine holding stubs, read first as `RunReplay.step` reads them before it runs one
  itself (`Bank.readStubs`), gives the answer it gives on a machine that holds nothing, and leaves the program
  read. -/

def key (name : String) : ByteArray := Sha256.hash name.toUTF8

def slot : UInt64 := 1000

/-- The program at `id`, of the upgradeable loader, deployed at slot 100 with `elf`: its account and its
program data account (`tests/worker_loads.lean`'s). -/
def deployed (id elf : ByteArray) : Sbpf.Account × Sbpf.Account :=
  let holder := key s!"{Base58.encode id} data"
  (⟨id, Sbpf.loaderId, 1141440, Fast.push32 ByteArray.empty 2 ++ holder, true⟩,
   ⟨holder, Sbpf.loaderId, 5000000000, (Wire.putU64 (Fast.push32 ByteArray.empty 3) 100).push 1 ++ key "authority" ++ elf, false⟩)

def main : IO Unit := do
  let blockhash := key "blockhash"
  let m0 : Sbpf.Machine := { Sbpf.Machine.create ⟨slot, 0, 2, 2, 0⟩ 200000 with blockhash := blockhash }
  let payer := key "payer"
  let counted := key "counted"
  let counter := key "counter"
  let bad := key "bad"
  let closed := key "closed"
  let (counterProgram, counterHolder) := deployed counter (← IO.FS.readBinFile "tests/programs/counter.so")
  let (badProgram, badHolder) := deployed bad "\x7fELF, but not one".toUTF8
  let (closedProgram, closedHolder0) := deployed closed ByteArray.empty
  let closedHolder : Sbpf.Account := { closedHolder0 with data := ByteArray.empty, lamports := 1 }
  let cases : Array (String × ByteArray × Sbpf.Account × Sbpf.Account) :=
    #[("the counter", counter, counterProgram, counterHolder), ("one that does not verify", bad, badProgram, badHolder),
      ("one closed", closed, closedProgram, closedHolder)]
  for c in cases do
    let (name, id, program, holder) := c
    let accounts := #[program, holder]
    let read := ((⟨m0, accounts, blockhash, 5000⟩ : Bank.Bank).withPrograms #[id] false).machine
    let stubs : Bank.Bank := (⟨m0, accounts, blockhash, 5000⟩ : Bank.Bank).withProgramStubs #[id]
    let same := Parallel.versionOf read id == Parallel.versionOf stubs.machine id
    IO.println s!"{name}: the version as a stub is the one read: {same}; registered {Bank.hasProgram stubs id}, a stub {Bank.isStub stubs id}"
    -- (a transaction calling it, run on the machine with the stub, and on one with nothing registered)
    let ix : Tx.Instruction := ⟨id, #[⟨counted, false, true⟩], ByteArray.empty.push 1⟩
    let tx := Tx.sign (Tx.compile payer #[ix] blockhash) #[]
    let own : Array Sbpf.Account := #[⟨payer, Sbpf.systemProgram, 1000000000, ByteArray.empty, false⟩,
      ⟨counted, id, 10000000, Sbpf.zeros ByteArray.empty 8, false⟩, program, holder]
    let readFirst := (⟨stubs.machine, own, blockhash, 5000⟩ : Bank.Bank).readStubs tx.message.keys
    let onStubs := readFirst.process tx false
    let fresh := (⟨m0, own, blockhash, 5000⟩ : Bank.Bank).process tx false
    let answers := Parallel.answer onStubs own == Parallel.answer fresh own
    IO.println s!"  a transaction calling it: {if fresh.error == "" then "ran" else fresh.error}, {fresh.units} units; the same on the stub: {answers && onStubs.error == fresh.error && onStubs.units == fresh.units}; a stub after it: {Bank.isStub onStubs.bank id}"
