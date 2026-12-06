import Ipc

/-! A worker of `leansol replay` waits for its next message by looking, then sleeping (`Ipc.Ring.waitPop`):
here two processes play ping-pong over two rings, the child waiting as a worker does, in four ways:

- looking for a second (it never sleeps: as `--worker-spin-us` large, or the default `spinTries`);
- looking for 0 us (it sleeps every time, and each ping wakes it);
- looking for 200 us, pinged every 50 us (it is still looking when the next comes);
- looking for 200 us, pinged every 1000 us (it has gone to sleep by then).

Every ping must be answered, in order, within half a second, in each way: the wake-up handshake loses none. (The
child sleeps up to a minute at a time, so a wake-up lost would leave a ping unanswered that long.) With `--time` (not in
the suite: timings are for a quiet machine, `taskset` to two cores) it also says, for each way, the round
trip and what the push of the ping cost the parent (a `FUTEX_WAKE` when the child sleeps), p50/p99/most in
microseconds, and how long the default 2,000,000 looks at an empty ring take.

    build/tests/wake [--time [ROUNDS]] -/

/-- The child: answers each ping with a pong of the same tag, until tag 0. -/
def child (ping pong : Ipc.Ring) (spinUs : UInt64) : IO Unit := do
  repeat
    match ← ping.waitPop spinUs 60000 with
    | none => pure ()
    | some m =>
      let _ ← pong.push m.tag m.data
      if m.tag == 0 then
        return

/-- Waits `us` microseconds, awake. -/
def busy (us : UInt64) : IO Unit := do
  let start ← Sys.nowUs
  while (← Sys.nowUs) - start < us do
    Mem.pause

/-- p50, p99 and the most of a histogram of microseconds (the last bucket holds all from it on). -/
def percentiles (h : Array UInt64) (n : UInt64) : String := Id.run do
  let mut seen : UInt64 := 0
  let mut p50 : Nat := 0
  let mut p99 : Nat := 0
  let mut most : Nat := 0
  let mut got50 := false
  let mut got99 := false
  for hk : k in [0:h.size] do
    let c := h[k]
    seen := seen + c
    if !got50 && 2 * seen >= n then
      p50 := k
      got50 := true
    if !got99 && 100 * seen >= 99 * n then
      p99 := k
      got99 := true
    if c != 0 then
      most := k
  return s!"p50 {p50} p99 {p99} most {most}{if most + 1 == h.size then "+" else ""}"

def bump (h : Array UInt64) (us : UInt64) : Array UInt64 :=
  let k := min us.toNat (h.size - 1)
  if hk : k < h.size then h.set k (h[k] + 1) hk else h

/-- One way of waiting: `rounds` pings `gapUs` apart; whether every one was answered, in order; the round
trips and the pushes' cost. -/
def trial (name : String) (spinUs gapUs : UInt64) (rounds : Nat) (timed : Bool) : IO Unit := do
  let ping ← Ipc.Ring.create 16 64 (← Ipc.Waiter.create)
  let pong ← Ipc.Ring.create 16 64 (← Ipc.Waiter.create)
  let pid ← Sys.fork
  if pid == 0 then
    child ping pong spinUs
    Sys.exit 0
  let mut trips : Array UInt64 := Array.replicate 2001 0
  let mut pushes : Array UInt64 := Array.replicate 2001 0
  let mut answered := 0
  let mut inOrder := true
  for r in [0:rounds] do
    busy gapUs
    let tag := (r + 1).toUInt64
    let t0 ← Sys.nowUs
    let _ ← ping.push tag (ByteArray.empty.push 7)
    let t1 ← Sys.nowUs
    let mut got : Option Ipc.Msg := none
    let mut waited : UInt64 := 0
    while got.isNone && waited < 500000 do
      got ← pong.pop
      if got.isNone then
        Mem.pause
        waited := (← Sys.nowUs) - t0
    let t2 ← Sys.nowUs
    match got with
    | some m =>
      answered := answered + 1
      if m.tag != tag then
        inOrder := false
    | none => inOrder := false
    trips := bump trips (t2 - t0)
    pushes := bump pushes (t1 - t0)
  let _ ← ping.push 0 (ByteArray.empty.push 7)
  -- (its answer to tag 0, then it has ended)
  let mut last : Option Ipc.Msg := none
  let mut tries := 0
  while last.isNone && tries < 5000 do
    last ← pong.recv 1
    tries := tries + 1
  -- (and it is gone: had pings been lost, the ring may have been full for tag 0, and it would wait on)
  Sys.kill pid 9
  for _ in [0:1000] do
    if (← Sys.reapChild) == pid then
      break
    IO.sleep 1
  IO.println s!"{name}: {answered} of {rounds} pings answered{if inOrder then ", in order" else ", NOT in order"}"
  if timed then
    IO.println s!"  round trip us: {percentiles trips rounds.toUInt64}; push us: {percentiles pushes rounds.toUInt64}"

def main : IO Unit := do
  let argc ← Sys.argc
  let timed := argc > 1 && (← Sys.arg 1) == "--time"
  let mut given := 0
  if argc > 2 then
    for c in (← Sys.arg 2).toUTF8 do
      if c >= 48 && c <= 57 then
        given := 10 * given + (c - 48).toNat
  let rounds := if timed then (if given != 0 then given else 20000) else 200
  trial "looking (never sleeps)" 1000000 50 rounds timed
  trial "sleeping at once" 0 50 rounds timed
  trial "looking 200 us, pinged every 50 us" 200 50 rounds timed
  trial "looking 200 us, pinged every 1000 us" 200 1000 rounds timed
  if timed then
    let empty ← Ipc.Ring.create 16 64 (← Ipc.Waiter.create)
    let start ← Sys.nowUs
    let mut found := false
    for _ in [0:2000000] do
      if !(← empty.isEmpty) then
        found := true
    IO.println s!"2,000,000 looks at an empty ring: {(← Sys.nowUs) - start} us{if found then " (one found a message)" else ""}"
