import Parallel

/-! When a worker is sent a transaction with an account it is to hold for the block (sent by its address
alone) and does not hold it, it runs nothing and answers so (`Parallel.worker`, the `missing` branch). The
programs sent with that transaction were taken as registered there when it was sent (`Worker.request`). So
that the executor's view of the worker and the worker itself agree: the worker registers none of them and
forgets whatever it held of them; the executor takes them as not registered there
(`Worker.unregister`), and has the worker forget them again with its next transaction, in case one it had in
hand after that one registered one of them itself, without its code.

One worker is started as `replay` starts it and told of a block. Transaction 0 calls the counter program,
sent with its code, and with the counter's account by its address alone, which the worker does not hold.
Transaction 1, sent right after as `RunReplay.step` sends one while 0 is in hand, calls the counter
without its code (the executor's view then has it registered there). Then 0's answer is taken as `step` takes
it, and transaction 2 calls the counter as the executor's view now says it is to be sent. The worker must not
have the counter after 0 (1 cannot run it), and 2 must give the executor's own answer, after the worker
forgot what 1 registered. Native only: it forks. -/

def key (name : String) : ByteArray := Sha256.hash name.toUTF8

def slot : UInt64 := 1000

/-- The program at `id`, of the upgradeable loader, deployed at slot 100 with `elf`: its account and its
program data account. -/
def deployed (id elf : ByteArray) : Sbpf.Account × Sbpf.Account :=
  let holder := key s!"{Base58.encode id} data"
  (⟨id, Sbpf.loaderId, 1141440, Fast.push32 ByteArray.empty 2 ++ holder, true⟩,
   ⟨holder, Sbpf.loaderId, 5000000000, (Wire.putU64 (Fast.push32 ByteArray.empty 3) 100).push 1 ++ key "authority" ++ elf, false⟩)

/-- Sends transaction `tx` with `accounts` (its own, `declared` of them, then the program data) to `worker` as
`step` does, those at `byAddress` by their address alone: the worker as the executor then sees it, and the
programs sent with it. -/
def send (worker : Parallel.Worker) (m : Sbpf.Machine) (tx : Tx.Transaction) (accounts : Array Sbpf.Account) (declared : Nat)
    (byAddress : Array Bool) : IO (Parallel.Worker × Array ByteArray) := do
  let (lacking, _) := worker.lacks m accounts
  let (next, out, how, drop) := worker.request m accounts declared lacking byAddress 0 slot
  let pushed ← Parallel.sendTx worker.ask worker.forget tx.serialize m.blockhash out how lacking drop
  if !pushed then
    IO.println "the transaction could not be sent"
  return (next, lacking)

def hear (worker : Parallel.Worker) : IO ByteArray := do
  let mut got : Option Ipc.Msg := none
  let start ← Sys.monoMs
  while got.isNone && (← Sys.monoMs) - start < 10000 do
    got ← worker.hear.recv 1000
  return match got with | some x => x.data | none => ByteArray.empty

def main : IO Unit := do
  let ask0 ← Ipc.Ring.createLazy 4 (Parallel.messageMost + 4096) (← Ipc.Waiter.create)
  let hearRing ← Ipc.Ring.createLazy 4 (Parallel.messageMost + 4096) (← Ipc.Waiter.create)
  let pid ← Sys.fork
  if pid == 0 then
    Sys.dieWithParent
    Parallel.worker ask0 hearRing "build/tests/worker_missing-programs.bin" Parallel.spinDefault 0 ""
    Sys.exit 0
  let mut worker : Parallel.Worker := ⟨ask0, hearRing, Array.emptyWithCapacity 0, Parallel.indexOf (Array.emptyWithCapacity 0),
    Array.emptyWithCapacity 0, Array.emptyWithCapacity 4, false, pid, Array.emptyWithCapacity 0⟩
  let blockhash := key "blockhash"
  let mut m : Sbpf.Machine := { Sbpf.Machine.create ⟨slot, 0, 2, 2, 0⟩ 200000 with blockhash := blockhash }
  let _ ← ask0.push 0 (Parallel.blockMessage m)
  let counter := key "counter"
  let (program, holder) := deployed counter (← IO.FS.readBinFile "tests/programs/counter.so")
  let payer := key "payer"
  let counted := key "counted"
  let ix : Tx.Instruction := ⟨counter, #[⟨counted, false, true⟩], ByteArray.empty.push 1⟩
  let tx := Tx.sign (Tx.compile payer #[ix] blockhash) #[]
  let own : Array Sbpf.Account := #[⟨payer, Sbpf.systemProgram, 1000000000, ByteArray.empty, false⟩,
    ⟨counted, counter, 10000000, Sbpf.zeros ByteArray.empty 8, false⟩, program]
  let accounts := own.push holder
  m := ((⟨m, accounts, blockhash, 5000⟩ : Bank.Bank).withPrograms (tx.message.keys) false).machine
  let expected := Parallel.answer ((⟨m, own, blockhash, 5000⟩ : Bank.Bank).process tx false) own
  -- transaction 0: the counter's account by its address alone, which the worker does not hold
  let (after0, sent0) ← send worker m tx accounts own.size #[false, true, false, false]
  IO.println s!"transaction 0: the counter sent with it: {sent0.size == 1}; then held there, as the executor sees it: {after0.has (Parallel.versionOf m counter)}"
  -- transaction 1, while 0 is in hand: the counter is taken as registered there, so it goes without its code
  let (after1, sent1) ← send after0 m tx accounts own.size #[false, false, false, false]
  IO.println s!"transaction 1: sent with no program: {sent1.size == 0}"
  let answer0 ← hear worker
  IO.println s!"transaction 0: answered that it did not hold an account it was to hold: {answer0.size == 1 && Wire.u8 answer0 0 == 2}"
  let answer1 ← hear worker
  IO.println s!"transaction 1: the executor's own answer: {answer1.size >= expected.size && answer1.extract 0 expected.size == expected} (the worker had no counter)"
  -- (0's answer taken as `step` takes it: the programs sent with it are not registered there)
  worker := after1.unregister sent0
  IO.println s!"after: the counter held there, as the executor sees it: {worker.has (Parallel.versionOf m counter)}; to be forgotten first: {worker.dropFirst.size}"
  -- transaction 2: as the executor's view says, with the counter's code
  let (after2, sent2) ← send worker m tx accounts own.size #[false, false, false, false]
  let answer2 ← hear worker
  IO.println s!"transaction 2: the counter sent with it: {sent2.size == 1}; the executor's own answer: {answer2.size >= expected.size && answer2.extract 0 expected.size == expected}"
  IO.println s!"then held there, as the executor sees it: {after2.has (Parallel.versionOf m counter)}; to be forgotten first: {after2.dropFirst.size}"
  Sys.kill pid 9
