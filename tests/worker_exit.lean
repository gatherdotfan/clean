import Parallel

/-! A process that runs transactions for `leansol replay` (`Parallel.worker`) can die: the kernel's OOM killer,
a crash in a program's machine code, an operator's `kill`. The executor must then not wait for it forever.

Here two workers are started as `replay` starts them (rings made before `fork`, every answer ring waking one
waiter), one of them is killed with SIGKILL, and the accounts of a block are hashed across both
(`Parallel.hashAll`, as `replay` hashes what a block changed). The work goes to the dead worker's ring as to
a live one's; what must not happen is that `hashAll` then waits for its answer with no end. It may finish
the work some other way or stop with an error: either is fine, so long as it ends. The test gives it 10 s,
then kills it and says it was still waiting.

`RunReplay.Aside.drain` and the loop in `RunReplay` that waits for the answers of transactions sent to the
workers wait the same way (`recv 1000` until something comes); they cannot be reached from a test, as
`RunReplay` has a `main` of its own. Native only: it forks and kills processes. -/

/-- `n` account inputs, each of its own bytes: enough (64 or more) for `hashAll` to share them out. -/
def inputs (n : Nat) : Array ByteArray := Id.run do
  let mut out : Array ByteArray := Array.emptyWithCapacity n
  for i in [0:n] do
    let mut b := ByteArray.emptyWithCapacity 200
    for j in [0:200] do
      b := b.push ((i * 7 + j) % 251).toUInt8
    out := out.push b
  return out

/-- Waits for child `pid`, blocking. -/
def waitFor (pid : UInt64) : IO Unit := do
  let st := Sys.scratch 8
  let _ ← Sys.syscall 61 pid (Unsafe.addr st + 24) 0 0 0 0

/-- Whether child `pid` ends within `ms` milliseconds (looked at every 50 ms, without blocking). -/
def endsWithin (pid ms : UInt64) : IO Bool := do
  let st := Sys.scratch 8
  let start ← Sys.monoMs
  let mut ended := false
  while !ended && (← Sys.monoMs) - start < ms do
    -- WNOHANG
    if (← Sys.syscall 61 pid (Unsafe.addr st + 24) 1 0 0 0) == pid then
      ended := true
    else
      IO.sleep 50
  return ended

/-- The executor's side: starts two workers, kills the second, and hashes `inputs` across both. -/
def executor : IO Unit := do
  let waiter ← Ipc.Waiter.create
  let mut pool : Array Parallel.Worker := Array.emptyWithCapacity 2
  let mut pids : Array UInt64 := Array.emptyWithCapacity 2
  for wi in [0:2] do
    let ask ← Ipc.Ring.createLazy 4 (Parallel.messageMost + 4096) (← Ipc.Waiter.create)
    let hear ← Ipc.Ring.createLazy 4 (Parallel.messageMost + 4096) waiter
    let pid ← Sys.fork
    if pid == 0 then
      Sys.dieWithParent
      Parallel.worker ask hear s!"build/tests/worker_exit-programs-{wi}.bin" Parallel.spinDefault 0 ""
      Sys.exit 0
    pids := pids.push pid
    pool := pool.push ⟨ask, hear, Array.emptyWithCapacity 0, Parallel.indexOf (Array.emptyWithCapacity 0),
      Array.emptyWithCapacity 0, Array.emptyWithCapacity 4, false, pid, Array.emptyWithCapacity 0⟩
  -- the second worker dies before it answers
  Sys.kill pids[1]! 9
  waitFor pids[1]!
  let xs := inputs 256
  let got ← Parallel.hashAll pool xs "" 0 0
  -- (what it returns, if it returns, is the hashes of all of them, worked out somewhere)
  Sys.exit (if got == Parallel.hashes xs 0 xs.size 0 then 0 else 1)

def main : IO Unit := do
  let pid ← Sys.fork
  if pid == 0 then
    executor
    Sys.exit 0
  let ended ← endsWithin pid 10000
  if !ended then
    Sys.kill pid 9
    waitFor pid
  IO.println s!"hashAll across two workers, one of them killed: {if ended then "ended" else "STILL WAITING after 10 s"}"
