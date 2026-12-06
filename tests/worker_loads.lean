import Parallel

/-! What a worker says of the programs it loaded for a transaction (`Parallel.Loads`), with its answer: the
programs it registered (read and verified), the largest of them, and whether machine code grew as the
transaction ran (runs translated as they first ran). `leansol replay --timing` adds these up for each block,
in the line that splits where its `accounts read` went (`RunReplay.Reads`).

One worker is started as `replay` starts it, told of a block, and sent transactions as `RunReplay.step` sends
them (`Parallel.Worker.lacks`, `Worker.request`, `sendTx`), each calling a program of the upgradeable loader:
the first time with its code (the worker lacks it), then again without. Each answer must be the one the
executor works out itself for the same transaction on the same accounts (`Parallel.answer` of
`Bank.process`): what is said of the programs comes after it, and changes nothing. Native only: it forks. -/

def key (name : String) : ByteArray := Sha256.hash name.toUTF8

def slot : UInt64 := 1000

/-- The program at `id`, of the upgradeable loader, deployed at slot 100 with `elf`: its account and its
program data account. -/
def deployed (id elf : ByteArray) : Sbpf.Account × Sbpf.Account :=
  let holder := key s!"{Base58.encode id} data"
  (⟨id, Sbpf.loaderId, 1141440, Fast.push32 ByteArray.empty 2 ++ holder, true⟩,
   ⟨holder, Sbpf.loaderId, 5000000000, (Wire.putU64 (Fast.push32 ByteArray.empty 3) 100).push 1 ++ key "authority" ++ elf, false⟩)

/-- The answer of the worker of `pool` to transaction `tx` with `accounts` (its own, then the program data), sent
as `step` sends one; with the worker as it is then. -/
def ask (worker : Parallel.Worker) (m : Sbpf.Machine) (tx : Tx.Transaction) (accounts : Array Sbpf.Account) (declared : Nat) :
    IO (Parallel.Worker × ByteArray) := do
  let (lacking, _) := worker.lacks m accounts
  let (next, out, how) := worker.request m accounts declared lacking (Array.emptyWithCapacity 0)
  let pushed ← Parallel.sendTx worker.ask worker.forget tx.serialize m.blockhash out how lacking
  if !pushed then
    IO.println "the transaction could not be sent"
  let mut got : Option Ipc.Msg := none
  let start ← Sys.monoMs
  while got.isNone && (← Sys.monoMs) - start < 10000 do
    got ← worker.hear.recv 1000
  return (next, match got with | some x => x.data | none => ByteArray.empty)

def main : IO Unit := do
  let ask0 ← Ipc.Ring.createLazy 4 (Parallel.messageMost + 4096) (← Ipc.Waiter.create)
  let hear ← Ipc.Ring.createLazy 4 (Parallel.messageMost + 4096) (← Ipc.Waiter.create)
  let pid ← Sys.fork
  if pid == 0 then
    Sys.dieWithParent
    Parallel.worker ask0 hear "build/tests/worker_loads-programs.bin"
    Sys.exit 0
  let mut worker : Parallel.Worker := ⟨ask0, hear, Array.emptyWithCapacity 0, Parallel.indexOf (Array.emptyWithCapacity 0),
    Array.emptyWithCapacity 0, Array.emptyWithCapacity 4, false, pid⟩
  let blockhash := key "blockhash"
  let mut m : Sbpf.Machine := { Sbpf.Machine.create ⟨slot, 0, 2, 2, 0⟩ 200000 with blockhash := blockhash }
  let _ ← ask0.push 0 (Parallel.blockMessage m)
  let elf ← IO.FS.readBinFile "tests/programs/counter.so"
  let id := key "counter"
  let (program, holder) := deployed id elf
  let payer := key "payer"
  let counted := key "counted"
  for round in [0:3] do
    -- (the counter program adds one to the number its account holds)
    let ix : Tx.Instruction := ⟨id, #[⟨counted, false, true⟩], ByteArray.empty.push 1⟩
    let tx := Tx.sign (Tx.compile payer #[ix] blockhash) #[]
    let own : Array Sbpf.Account := #[⟨payer, Sbpf.systemProgram, 1000000000 + round.toUInt64, ByteArray.empty, false⟩,
      ⟨counted, id, 10000000, Sbpf.zeros ByteArray.empty 8, false⟩, program]
    let accounts := own.push holder
    -- (the executor registers the program as `step` does, from the code among the accounts)
    m := ((⟨m, accounts, blockhash, 5000⟩ : Bank.Bank).withPrograms (tx.message.keys) false).machine
    let (next, answer) ← ask worker m tx accounts own.size
    worker := next
    let receipt := (⟨m, own, blockhash, 5000⟩ : Bank.Bank).process tx false
    let expected := Parallel.answer receipt own
    let l := Parallel.loadsOf answer
    IO.println s!"transaction {round}: {if receipt.error == "" then "ran" else receipt.error}, {receipt.units} units; the answer is the executor's own: {answer.size >= expected.size && answer.extract 0 expected.size == expected}"
    IO.println s!"  programs loaded {l.count}{if l.count != 0 then s!" (the largest {if l.key == id then "the counter" else Base58.encode l.key}, {l.bytes} bytes: its code {if l.bytes == holder.data.size.toUInt64 then "as stored" else "?"})" else ""}, machine code grew: {l.coldUs != 0}{if l.coldUs != 0 then s!" (most in {if l.grewKey == id then "the counter" else Base58.encode l.grewKey})" else ""}"
  Sys.kill pid 9
