import Parallel

/-! Programs registered on a worker before the first block (`leansol replay --warm-programs`): the executor
sends a worker the programs' accounts in a message of their own (`Parallel.registerMessage`, message 5), the
worker registers them as it registers those sent with a transaction and answers once it has, and the executor
counts them as held there (`Worker.warmed`). Then a transaction that calls one goes without its code
(`Worker.lacks` finds nothing lacking), the worker loads no program for it, and its answer is the one the
executor works out itself for the same transaction on the same accounts (`Parallel.answer` of `Bank.process`).

With `--warm-programs-fork` the executor registers them itself, then starts the worker from its machine
(`Parallel.workerFrom`): the worker holds them from the start, with no message, and the same holds; and again
with `--warm-code`, the worker told to translate their code ahead (`Parallel.workerAhead`).

The end of a run writes down the programs the workers hold, those called last first (`warmProgramsOf`), and
the next start reads them back (`warmProgramKeys`): each once, whatever number of workers holds it; nothing
from a file that is not one, or is cut short. Native only: it forks. -/

def key (name : String) : ByteArray := Sha256.hash name.toUTF8

def slot : UInt64 := 1000

def name (k : ByteArray) : String :=
  if k == key "counter" then "the counter" else if k == key "noop" then "the no-op" else Base58.encode k

/-- The program at `id`, of the upgradeable loader, deployed at slot 100 with `elf`: its account and its
program data account (`tests/worker_loads.lean`'s). -/
def deployed (id elf : ByteArray) : Sbpf.Account × Sbpf.Account :=
  let holder := key s!"{Base58.encode id} data"
  (⟨id, Sbpf.loaderId, 1141440, Fast.push32 ByteArray.empty 2 ++ holder, true⟩,
   ⟨holder, Sbpf.loaderId, 5000000000, (Wire.putU64 (Fast.push32 ByteArray.empty 3) 100).push 1 ++ key "authority" ++ elf, false⟩)

/-- The next message on `r`, waited for at most 10 s (empty if none came). -/
def answerOn (r : Ipc.Ring) : IO ByteArray := do
  let mut got : Option Ipc.Msg := none
  let start ← Sys.monoMs
  while got.isNone && (← Sys.monoMs) - start < 10000 do
    got ← r.recv 1000
  return match got with | some x => x.data | none => ByteArray.empty

def heldNames (w : Parallel.Worker) : String := Id.run do
  let mut out := ""
  for p in w.programs do
    out := out ++ s!" {name (p.extract 0 32)} ({Parallel.stampAt p})"
  return out

def keyNames (keys : Array ByteArray) : String := Id.run do
  let mut out := ""
  for k in keys do
    out := out ++ s!" {name k}"
  return out

def main : IO Unit := do
  let ask0 ← Ipc.Ring.createLazy 4 (Parallel.messageMost + 4096) (← Ipc.Waiter.create)
  let hear ← Ipc.Ring.createLazy 4 (Parallel.messageMost + 4096) (← Ipc.Waiter.create)
  let pid ← Sys.fork
  if pid == 0 then
    Sys.dieWithParent
    Parallel.worker ask0 hear "build/tests/warm_programs-programs.bin" Parallel.spinDefault 0 ""
    Sys.exit 0
  let mut worker : Parallel.Worker := ⟨ask0, hear, Array.emptyWithCapacity 0, Parallel.indexOf (Array.emptyWithCapacity 0),
    Array.emptyWithCapacity 0, Array.emptyWithCapacity 4, false, pid, Array.emptyWithCapacity 0⟩
  let blockhash := key "blockhash"
  let mut m : Sbpf.Machine := { Sbpf.Machine.create ⟨slot, 0, 2, 2, 0⟩ 200000 with blockhash := blockhash }
  let counter := key "counter"
  let noop := key "noop"
  let (counterProgram, counterHolder) := deployed counter (← IO.FS.readBinFile "tests/programs/counter.so")
  let (noopProgram, noopHolder) := deployed noop (← IO.FS.readBinFile "tests/programs/noop.so")
  -- (before the first block: the executor registers them, and sends them to the worker)
  let codes : Array Sbpf.Account := #[counterProgram, counterHolder, noopProgram, noopHolder]
  let ids : Array ByteArray := #[counter, noop]
  m := ((⟨m, codes, blockhash, 5000⟩ : Bank.Bank).withPrograms ids false).machine
  let _ ← ask0.push 0 (Parallel.registerMessage codes ids)
  let answer0 ← answerOn hear
  IO.println s!"registered before the first block: the worker answered as it should: {answer0.size == 1 && Wire.u8 answer0 0 == 5}"
  worker := worker.warmed m ids
  IO.println s!"  held there, none called yet:{heldNames worker}"
  -- (warmed again: nothing new is held)
  IO.println s!"  warmed again, still {(worker.warmed m ids).programs.size} held"
  let _ ← ask0.push 0 (Parallel.blockMessage m)
  let payer := key "payer"
  let counted := key "counted"
  -- (the counter in block 1000, the no-op in block 1001: each without its code)
  let calls : Array (Bool × UInt64) := #[(true, 1000), (false, 1001)]
  for hr : round in [0:calls.size] do
    let (isCounter, inSlot) := calls[round]
    let id := if isCounter then counter else noop
    let (program, holder) := if isCounter then (counterProgram, counterHolder) else (noopProgram, noopHolder)
    let ix : Tx.Instruction := if isCounter then ⟨id, #[⟨counted, false, true⟩], ByteArray.empty.push 1⟩ else ⟨id, #[], ByteArray.empty⟩
    let tx := Tx.sign (Tx.compile payer #[ix] blockhash) #[]
    let mut own : Array Sbpf.Account := #[⟨payer, Sbpf.systemProgram, 1000000000 + round.toUInt64, ByteArray.empty, false⟩]
    if isCounter then
      own := own.push ⟨counted, id, 10000000, Sbpf.zeros ByteArray.empty 8, false⟩
    own := own.push program
    let accounts := own.push holder
    let (lacking, _) := worker.lacks m accounts
    let (next, out, how, drop) := worker.request m accounts own.size lacking (Array.emptyWithCapacity 0) 0 inSlot
    let pushed ← Parallel.sendTx worker.ask worker.forget tx.serialize m.blockhash out how lacking drop
    worker := next
    let answer ← answerOn hear
    let receipt := (⟨m, own, blockhash, 5000⟩ : Bank.Bank).process tx false
    let expected := Parallel.answer receipt own
    let l := Parallel.loadsOf answer
    IO.println s!"transaction {round} (block {inSlot}, {name id}): sent {pushed}, its code sent with it: {lacking.size != 0}; {if receipt.error == "" then "ran" else receipt.error}, {receipt.units} units; the answer is the executor's own: {answer.size >= expected.size && answer.extract 0 expected.size == expected}; programs loaded {l.count}"
  IO.println s!"held there:{heldNames worker}"
  -- the file: called last first, each once (two workers hold the counter, one called in a later block there)
  let other : Parallel.Worker := worker.withPrograms #[Wire.putU64 (Parallel.versionOf m counter) 1005]
  let file := Parallel.warmProgramsOf #[worker, other]
  let keys := Parallel.warmProgramKeys file
  IO.println s!"the file: {file.size} bytes, read back:{keyNames keys}"
  let mine := Parallel.warmProgramKeys (Parallel.warmProgramsOf #[worker])
  IO.println s!"  of the first worker alone:{keyNames mine}"
  IO.println s!"  cut short: {(Parallel.warmProgramKeys (file.extract 0 (file.size - 1))).size} read; not one: {(Parallel.warmProgramKeys ("hotkeys1".toUTF8 ++ file.extract 8 file.size)).size} read; empty: {(Parallel.warmProgramKeys ByteArray.empty).size} read"
  Sys.kill pid 9
  -- with --warm-programs-fork: a worker started from a machine that holds them; with --warm-code, also told to
  -- translate their code ahead (`Parallel.workerAhead`: here from their first instruction)
  for mode in [0:2] do
    let mut ahead : Array WarmCode.Entry := Array.emptyWithCapacity 2
    for id in #[counter, noop] do
      let m0 : Sbpf.Machine := ((⟨{ Sbpf.Machine.create ⟨slot, 0, 2, 2, 0⟩ 200000 with blockhash := blockhash }, codes, blockhash, 5000⟩ : Bank.Bank).withPrograms ids true).machine
      let p := m0.programs[m0.find id]!
      let keys := p.shareKeys id
      ahead := ahead.push ⟨id, keys.1, keys.2, p.count, #[0]⟩
    let ask1 ← Ipc.Ring.createLazy 4 (Parallel.messageMost + 4096) (← Ipc.Waiter.create)
    let hear1 ← Ipc.Ring.createLazy 4 (Parallel.messageMost + 4096) (← Ipc.Waiter.create)
    let m1 : Sbpf.Machine := ((⟨{ Sbpf.Machine.create ⟨slot, 0, 2, 2, 0⟩ 200000 with blockhash := blockhash }, codes, blockhash, 5000⟩ : Bank.Bank).withPrograms ids true).machine
    let pid1 ← Sys.fork
    if pid1 == 0 then
      Sys.dieWithParent
      if mode == 0 then
        Parallel.workerFrom m1 ask1 hear1 "build/tests/warm_programs-programs-1.bin" Parallel.spinDefault 0 ""
      else
        Parallel.workerAhead m1 ask1 hear1 "build/tests/warm_programs-programs-1.bin" Parallel.spinDefault 0 "" ahead #[0, 1]
      Sys.exit 0
    let mut forked : Parallel.Worker := (⟨ask1, hear1, Array.emptyWithCapacity 0, Parallel.indexOf (Array.emptyWithCapacity 0),
      Array.emptyWithCapacity 0, Array.emptyWithCapacity 4, false, pid1, Array.emptyWithCapacity 0⟩ : Parallel.Worker).warmed m1 ids
    IO.println s!"started from a machine that holds them{if mode == 0 then "" else ", their code to translate ahead"}:{heldNames forked}"
    let _ ← ask1.push 0 (Parallel.blockMessage m1)
    for hr : round in [0:calls.size] do
      let (isCounter, inSlot) := calls[round]
      let id := if isCounter then counter else noop
      let (program, holder) := if isCounter then (counterProgram, counterHolder) else (noopProgram, noopHolder)
      let ix : Tx.Instruction := if isCounter then ⟨id, #[⟨counted, false, true⟩], ByteArray.empty.push 1⟩ else ⟨id, #[], ByteArray.empty⟩
      let tx := Tx.sign (Tx.compile payer #[ix] blockhash) #[]
      let mut own : Array Sbpf.Account := #[⟨payer, Sbpf.systemProgram, 1000000000 + round.toUInt64, ByteArray.empty, false⟩]
      if isCounter then
        own := own.push ⟨counted, id, 10000000, Sbpf.zeros ByteArray.empty 8, false⟩
      own := own.push program
      let accounts := own.push holder
      let (lacking, _) := forked.lacks m1 accounts
      let (next, out, how, drop) := forked.request m1 accounts own.size lacking (Array.emptyWithCapacity 0) 0 inSlot
      let pushed ← Parallel.sendTx forked.ask forked.forget tx.serialize m1.blockhash out how lacking drop
      forked := next
      let answer ← answerOn hear1
      let receipt := (⟨m1, own, blockhash, 5000⟩ : Bank.Bank).process tx false
      let expected := Parallel.answer receipt own
      let l := Parallel.loadsOf answer
      IO.println s!"transaction {round} (block {inSlot}, {name id}): sent {pushed}, its code sent with it: {lacking.size != 0}; {if receipt.error == "" then "ran" else receipt.error}, {receipt.units} units; the answer is the executor's own: {answer.size >= expected.size && answer.extract 0 expected.size == expected}; programs loaded {l.count}"
    Sys.kill pid1 9
