import Parallel

/-! What a worker's memory does as it is sent ever more programs (finding E20 of mainnet run 4: the workers'
own memory grew from 12.3 GB to 30 GB in 2 h 40 min, and refilled after a restart).

    build/leanc -I rt -I lib -I client -o build/bench-worker-programs deploy/ec2/bench/worker_programs.lean
    taskset -c 4,5 build/bench-worker-programs [PROGRAMS [BUDGET_MB]]      (defaults 400, 64; 0: no bound)

One worker is started as `replay` starts it, and sent one transaction for each of PROGRAMS programs of its
own (Token-2022's code, tests/programs/spl_token_2022-10.0.0.so, 1.38 MB, under an address of each), one
block a program, as `RunReplay.step` sends them (`Worker.lacks`, `Worker.request`, `sendTx`): an
InitializeMint2 on a mint of its own. Then the first 50 are called again. The worker's own memory (RssAnon of
/proc/PID/status, as the run's procs.log counts it) is read every 50 programs. Run it holding every program (BUDGET_MB 0, as at main), then at most BUDGET_MB of
code: each answer's outcome (all of it but what the worker says of its time and programs) is hashed into
`digest`, which must be the same both times. -/

def key (name : String) : ByteArray := Sha256.hash name.toUTF8

/-- A number field of /proc/PID/status, in kB. -/
def statusKb (pid : UInt64) (field : String) : IO Nat := do
  let text ← Sys.readFile s!"/proc/{pid}/status" 65536
  let f := field.toUTF8
  for i in [0:text.size] do
    let mut hit := i + f.size <= text.size
    for j in [0:f.size] do
      if hit && text.get! (i + j) != f.get! j then
        hit := false
    if hit then
      let mut n := 0
      let mut k := i + f.size
      while k < text.size && text.get! k != 10 do
        let c := text.get! k
        if c >= 48 && c <= 57 then
          n := 10 * n + (c - 48).toNat
        k := k + 1
      return n
  return 0

def argNat (i : Nat) (default : Nat) : IO Nat := do
  if (← Sys.argc) <= i then
    return default
  let mut n := 0
  for c in (← Sys.arg i).toUTF8 do
    if c >= 48 && c <= 57 then
      n := 10 * n + (c - 48).toNat
  return n

/-- One run: PROGRAMS programs to a fresh worker holding at most `budget` bytes of code. The digest of the
answers' outcomes, and the line of memory readings. -/
def run (elf : ByteArray) (programs : Nat) (budget : UInt64) : IO (ByteArray × String) := do
  let ask0 ← Ipc.Ring.createLazy 4 (Parallel.messageMost + 4096) (← Ipc.Waiter.create)
  let hear ← Ipc.Ring.createLazy 4 (Parallel.messageMost + 4096) (← Ipc.Waiter.create)
  let pid ← Sys.fork
  if pid == 0 then
    Sys.dieWithParent
    Parallel.worker ask0 hear "/dev/null" Parallel.spinDefault 0 ""
    Sys.exit 0
  let mut worker : Parallel.Worker := ⟨ask0, hear, Array.emptyWithCapacity 0, Parallel.indexOf (Array.emptyWithCapacity 0),
    Array.emptyWithCapacity 0, Array.emptyWithCapacity 4, false, pid, Array.emptyWithCapacity 0⟩
  let blockhash := key "blockhash"
  let mut m : Sbpf.Machine := { Sbpf.Machine.create ⟨100000, 0, 2, 2, 0⟩ 200000 with blockhash := blockhash }
  let _ ← ask0.push 0 (Parallel.blockMessage m)
  let payer := key "payer"
  let mut digest := Sha256.hash ByteArray.empty
  let mut line := s!"  start {(← statusKb pid "RssAnon:") / 1024} MB"
  let mut sent : UInt64 := 0
  let started ← Sys.monoMs
  for n in [0:programs + 50] do
    let i := if n < programs then n else n - programs
    let id := key s!"program {i}"
    let holder := key s!"program {i} data"
    let program : Sbpf.Account := ⟨id, Sbpf.loaderId, 1141440, Fast.push32 ByteArray.empty 2 ++ holder, true⟩
    let code : Sbpf.Account := ⟨holder, Sbpf.loaderId, 5000000000, (Wire.putU64 (Fast.push32 ByteArray.empty 3) 100).push 1 ++ key "authority" ++ elf, false⟩
    let mint := key s!"mint {n}"
    let ix : Tx.Instruction := ⟨id, #[⟨mint, false, true⟩], ((ByteArray.empty.push 20).push 6) ++ payer ++ (ByteArray.empty.push 0)⟩
    let tx := Tx.sign (Tx.compile payer #[ix] blockhash) #[]
    let own : Array Sbpf.Account := #[⟨payer, Sbpf.systemProgram, 1000000000000, ByteArray.empty, false⟩,
      ⟨mint, id, 10000000, Sbpf.zeros ByteArray.empty 82, false⟩, program]
    let accounts := own.push code
    -- (a block of its own: the worker holds the accounts it was sent for the block, until the next)
    m := { m with clock := ⟨100000 + n.toUInt64, 0, 2, 2, 0⟩ }
    let _ ← ask0.push 0 (Parallel.blockMessage m)
    m := ((⟨m, accounts, blockhash, 5000⟩ : Bank.Bank).withPrograms tx.message.keys false).machine
    let (lacking, _) := worker.lacks m accounts
    let (next, out, how, drop) := worker.request m accounts own.size lacking (Array.emptyWithCapacity 0) budget (100000 + n.toUInt64)
    worker := next
    let _ ← Parallel.sendTx ask0 false tx.serialize blockhash out how lacking drop
    let mut got : Option Ipc.Msg := none
    while got.isNone do
      got ← hear.recv 1000
    let answer := match got with | some x => x.data | none => ByteArray.empty
    -- (the outcome: the answer less what the worker says of its programs and time)
    let tail := Parallel.loadsBytes + 32
    digest := Sha256.hash (digest ++ answer.extract 0 (answer.size - min answer.size tail))
    sent := sent + 1
    if (n + 1) % 50 == 0 then
      line := line ++ s!", {n + 1} {(← statusKb pid "RssAnon:") / 1024} MB"
  let took := (← Sys.monoMs) - started
  Sys.kill pid 9
  return (digest, line ++ s!"; {sent} transactions in {took} ms")

def main : IO Unit := do
  let programs ← argNat 1 400
  let budgetMb ← argNat 2 64
  let elf ← IO.FS.readBinFile "tests/programs/spl_token_2022-10.0.0.so"
  let (d, l) ← run elf programs (1048576 * budgetMb.toUInt64)
  IO.println s!"{programs} programs of {elf.size} bytes each to one worker, then the first 50 again, {if budgetMb == 0 then "every program held" else s!"at most {budgetMb} MB of code held"}; its RssAnon:"
  IO.println l
  IO.println s!"digest {Base58.encode d}"
