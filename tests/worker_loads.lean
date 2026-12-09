import Parallel

/-! What a worker says of the programs it loaded for a transaction (`Parallel.Loads`), with its answer: the
programs it registered (read and verified), the largest of them, and whether machine code grew as the
transaction ran (runs translated as they first ran). `leansol replay --timing` adds these up for each block,
in the line that splits where its `accounts read` went (`RunReplay.Reads`).

One worker is started as `replay` starts it, told of a block, and sent transactions as `RunReplay.step` sends
them (`Parallel.Worker.lacks`, `Worker.request`, `sendTx`), each calling a program of the upgradeable loader:
the first time with its code (the worker lacks it), then again without. Each answer must be the one the
executor works out itself for the same transaction on the same accounts (`Parallel.answer` of
`Bank.process`): what is said of the programs comes after it, and changes nothing.

The worker holds at most so much of programs' code (`--program-cache`): beyond it, it is told to forget those
called there least lately (`Worker.request`, `Parallel.dropPrograms`), and is sent one's code again when it is
next called there. A program changed since the worker registered it (`RunReplay.step`, when a transaction it
kept changed one of the upgradeable loader) is no longer counted as held there, and the worker is told to
forget it with its next transaction (`Worker.dropFirst`), before it is sent its code again. The answers stay
the executor's own. Native only: it forks. -/

def key (name : String) : ByteArray := Sha256.hash name.toUTF8

def slot : UInt64 := 1000

def name (k : ByteArray) : String :=
  if k == key "counter" then "the counter" else if k == key "noop" then "the no-op" else Base58.encode k

/-- The program at `id`, of the upgradeable loader, deployed at slot 100 with `elf`: its account and its
program data account. -/
def deployed (id elf : ByteArray) : Sbpf.Account × Sbpf.Account :=
  let holder := key s!"{Base58.encode id} data"
  (⟨id, Sbpf.loaderId, 1141440, Fast.push32 ByteArray.empty 2 ++ holder, true⟩,
   ⟨holder, Sbpf.loaderId, 5000000000, (Wire.putU64 (Fast.push32 ByteArray.empty 3) 100).push 1 ++ key "authority" ++ elf, false⟩)

/-- The answer of the worker to transaction `tx` with `accounts` (its own, then the program data), sent as `step`
sends one in a block of `slot`, the worker holding at most `budget` bytes of programs' code; with the worker as
it is then, and the programs it was told to forget. -/
def ask (worker : Parallel.Worker) (m : Sbpf.Machine) (tx : Tx.Transaction) (accounts : Array Sbpf.Account) (declared : Nat)
    (budget slot : UInt64) : IO (Parallel.Worker × ByteArray × Array ByteArray) := do
  let (lacking, _) := worker.lacks m accounts
  let (next, out, how, drop) := worker.request m accounts declared lacking (Array.emptyWithCapacity 0) budget slot
  let pushed ← Parallel.sendTx worker.ask worker.forget tx.serialize m.blockhash out how lacking drop
  if !pushed then
    IO.println "the transaction could not be sent"
  let mut got : Option Ipc.Msg := none
  let start ← Sys.monoMs
  while got.isNone && (← Sys.monoMs) - start < 10000 do
    got ← worker.hear.recv 1000
  return (next, match got with | some x => x.data | none => ByteArray.empty, drop)

def main : IO Unit := do
  let ask0 ← Ipc.Ring.createLazy 4 (Parallel.messageMost + 4096) (← Ipc.Waiter.create)
  let hear ← Ipc.Ring.createLazy 4 (Parallel.messageMost + 4096) (← Ipc.Waiter.create)
  let pid ← Sys.fork
  if pid == 0 then
    Sys.dieWithParent
    Parallel.worker ask0 hear "build/tests/worker_loads-programs.bin" Parallel.spinDefault 0 ""
    Sys.exit 0
  let mut worker : Parallel.Worker := ⟨ask0, hear, Array.emptyWithCapacity 0, Parallel.indexOf (Array.emptyWithCapacity 0),
    Array.emptyWithCapacity 0, Array.emptyWithCapacity 4, false, pid, Array.emptyWithCapacity 0⟩
  let blockhash := key "blockhash"
  let mut m : Sbpf.Machine := { Sbpf.Machine.create ⟨slot, 0, 2, 2, 0⟩ 200000 with blockhash := blockhash }
  let _ ← ask0.push 0 (Parallel.blockMessage m)
  let counter := key "counter"
  let noop := key "noop"
  let (counterProgram, counterHolder) := deployed counter (← IO.FS.readBinFile "tests/programs/counter.so")
  let (noopProgram, noopHolder) := deployed noop (← IO.FS.readBinFile "tests/programs/noop.so")
  let payer := key "payer"
  let counted := key "counted"
  -- (the worker holds at most 1,500 bytes of programs' code: the counter's is 1,301, the no-op's 397. Three
  -- transactions call the counter in block 1000; then one the no-op in block 1001, and the counter is to be
  -- forgotten; then one the counter in block 1002, which is sent its code again, and the no-op is forgotten;
  -- then the counter is taken as changed, as `step` takes a program a transaction kept changed, and one calls
  -- it in block 1003: the worker forgets what it held of it, and is sent its code again)
  let calls : Array (Bool × UInt64) := #[(true, 1000), (true, 1000), (true, 1000), (false, 1001), (true, 1002), (true, 1003)]
  for hr : round in [0:calls.size] do
    let (isCounter, inSlot) := calls[round]
    if round == 5 then
      let mut others : Array ByteArray := Array.emptyWithCapacity 4
      for p in worker.programs do
        if p.extract 0 32 != counter then
          others := others.push p
      worker := { worker.withPrograms others with dropFirst := worker.dropFirst.push counter }
    let id := if isCounter then counter else noop
    let (program, holder) := if isCounter then (counterProgram, counterHolder) else (noopProgram, noopHolder)
    -- (the counter program adds one to the number its account holds; the no-op does nothing)
    let ix : Tx.Instruction := if isCounter then ⟨id, #[⟨counted, false, true⟩], ByteArray.empty.push 1⟩ else ⟨id, #[], ByteArray.empty⟩
    let tx := Tx.sign (Tx.compile payer #[ix] blockhash) #[]
    let mut own : Array Sbpf.Account := #[⟨payer, Sbpf.systemProgram, 1000000000 + round.toUInt64, ByteArray.empty, false⟩]
    if isCounter then
      own := own.push ⟨counted, id, 10000000, Sbpf.zeros ByteArray.empty 8, false⟩
    own := own.push program
    let accounts := own.push holder
    -- (the executor registers the program as `step` does, from the code among the accounts)
    m := ((⟨m, accounts, blockhash, 5000⟩ : Bank.Bank).withPrograms (tx.message.keys) false).machine
    let (next, answer, drop) ← ask worker m tx accounts own.size 1500 inSlot
    worker := next
    let receipt := (⟨m, own, blockhash, 5000⟩ : Bank.Bank).process tx false
    let expected := Parallel.answer receipt own
    let l := Parallel.loadsOf answer
    IO.println s!"transaction {round} (block {inSlot}, {name id}): {if receipt.error == "" then "ran" else receipt.error}, {receipt.units} units; the answer is the executor's own: {answer.size >= expected.size && answer.extract 0 expected.size == expected}"
    IO.println s!"  programs loaded {l.count}{if l.count != 0 then s!" (the largest {name l.key}, {l.bytes} bytes: its code {if l.bytes == holder.data.size.toUInt64 then "as stored" else "?"})" else ""}, machine code grew: {l.coldUs != 0}{if l.coldUs != 0 then s!" (most in {name l.grewKey}; in all by as many bytes, one program having grown: {l.grewAll == l.grew && l.grew != 0})" else ""}"
    let mut held := ""
    for p in worker.programs do
      held := held ++ s!" {name (p.extract 0 32)}"
    IO.println s!"  told to forget {drop.size}{if h : 0 < drop.size then s!" ({name drop[0]})" else ""}; holds:{held}"
  Sys.kill pid 9
