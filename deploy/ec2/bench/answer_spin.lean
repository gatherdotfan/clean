import Parallel

/-! How long a transaction takes to go to a worker and come back, as `RunReplay.step` waits for its answer.

    answer_spin VARIANT WORKERS DELAY_US REQUESTS

Starts WORKERS processes as `replay` starts its workers (rings made before `fork`, every answer ring waking one
waiter). Each takes requests as `Parallel.worker` does (`Parallel.spinPop`, then `recv`), works DELAY_US µs
(a transaction), and answers with `Parallel.send`. The executor's side gives each worker with nothing in
hand the next of REQUESTS requests, and waits for answers with a copy of `step`'s loop: the answers taken from
the rings, then the poll of the rings before sleeping, then the sleep on the waiter. VARIANT says which poll:

  old    as at ac2b114: the 20,000 rounds go on counting after an answer is seen
  new    the rounds stop once one is seen
  count  `old`, counting in which round an answer was first seen (not for timing)

`step` itself cannot be called from here (`RunReplay` has a `main` of its own), hence the copies; the rest is
the real code. Prints the time per request (round trip from the push to the answer being taken), main's CPU
time per request, and a check of every answer (`sum` must be the same for every variant). -/

def nowNs : IO UInt64 := do
  let ts := Sys.scratch 16
  let p := Unsafe.addr ts
  let _ ← Sys.syscall 228 1 (p + 24) 0 0 0 0
  let sec ← Mem.load64 (p + 24)
  let nsec ← Mem.load64 (p + 32)
  return sec * 1000000000 + nsec

/-- This process's CPU time (user and system), µs. -/
def cpuUs : IO UInt64 := do
  let ru := Sys.scratch 144
  let p := Unsafe.addr ru
  let _ ← Sys.syscall 98 0 (p + 24) 0 0 0 0
  let us ← Mem.load64 (p + 24)
  let uu ← Mem.load64 (p + 32)
  let ss ← Mem.load64 (p + 40)
  let su ← Mem.load64 (p + 48)
  return (us + ss) * 1000000 + uu + su

def u64le (x : UInt64) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity 8
  for k in [0:8] do
    b := b.push ((x >>> (8 * k).toUInt64) &&& 0xFF).toUInt8
  return b

/-- Request `id`: its number, then 2,040 bytes. -/
def requestOf (id : Nat) : ByteArray := Id.run do
  let mut b := u64le id.toUInt64
  for j in [0:2040] do
    b := b.push ((id + j) % 253).toUInt8
  return b

/-- The answer to a request: its number, then 1,016 bytes that depend on it. -/
def answerOf (id : UInt64) : ByteArray := Id.run do
  let mut b := u64le id
  for j in [0:1016] do
    b := b.push ((id.toNat * 31 + j) % 251).toUInt8
  return b

/-- A worker: as `Parallel.worker` takes its requests; tag 1 ends it. -/
def responder (ask hear : Ipc.Ring) (delayNs : UInt64) : IO Unit := do
  repeat
    let quick ← Parallel.spinPop ask 2000000
    let got ← if quick.isSome then pure quick else ask.recv 1000
    match got with
    | none => pure ()
    | some m =>
      if m.tag == 1 then
        Sys.exit 0
      let start ← nowNs
      if delayNs != 0 then
        while (← nowNs) - start < delayNs do
          pure ()
      Parallel.send hear (answerOf (Wire.u64 m.data 0))

def main : IO Unit := do
  let variant ← Sys.arg 1
  let workers := (← Sys.arg 2).toNat!
  let delayUs := (← Sys.arg 3).toNat!
  let requests := (← Sys.arg 4).toNat!
  let mode : Nat := if variant == "old" then 0 else if variant == "new" then 1 else 2
  let waiter ← Ipc.Waiter.create
  let mut pool : Array Parallel.Worker := Array.emptyWithCapacity workers
  for _ in [0:workers] do
    let ask ← Ipc.Ring.createLazy 4 (Parallel.messageMost + 4096) (← Ipc.Waiter.create)
    let hear ← Ipc.Ring.createLazy 4 (Parallel.messageMost + 4096) waiter
    let pid ← Sys.fork
    if pid == 0 then
      Sys.dieWithParent
      responder ask hear (delayUs.toUInt64 * 1000)
      Sys.exit 0
    pool := pool.push ⟨ask, hear, Array.emptyWithCapacity 0, Parallel.indexOf (Array.emptyWithCapacity 0),
      Array.emptyWithCapacity 0, Array.emptyWithCapacity 4, false, pid, Array.emptyWithCapacity 0⟩
  let template := requestOf 0
  let mut answers : Array ByteArray := Array.replicate requests ByteArray.empty
  let mut arrived : Array Nat := Array.emptyWithCapacity 16
  let mut sentAt : Array UInt64 := Array.replicate requests 0
  let tooLarge : Array Nat := Array.emptyWithCapacity 0
  let mut next := 0
  let mut taken := 0
  let mut latency : UInt64 := 0
  let mut buckets : Array Nat := Array.replicate 2001 0
  let mut sum : UInt64 := 0
  let mut bad := 0
  -- (mode count: spins entered, those that saw an answer, the rounds left after it was seen)
  let mut spins := 0
  let mut seen := 0
  let mut left := 0
  let mut sleeps := 0
  let cpu0 ← cpuUs
  let t0 ← nowNs
  while taken < requests do
    let mut t := 0
    let mut answered := ByteArray.empty
    repeat
      if ha : 0 < arrived.size then
        -- (the earliest that came)
        let mut best := 0
        for hk : k in [0:arrived.size] do
          if arrived[k] < (if hb : best < arrived.size then arrived[best] else 0) then
            best := k
        t := if hb : best < arrived.size then arrived[best] else arrived[0]
        answered := if hs : t < answers.size then answers[t] else ByteArray.empty
        arrived := Parallel.removeAt arrived best
        answers := if hs : t < answers.size then answers.set t ByteArray.empty hs else answers
        break
      -- (to each worker with nothing in hand, the next request)
      for wi in [0:pool.size] do
        if hw : wi < pool.size then
          let w := pool[wi]
          if w.queue.size == 0 && next < requests then
            let message := template.set! 0 (next % 256).toUInt8 |>.set! 1 ((next / 256) % 256).toUInt8 |>.set! 2 (next / 65536).toUInt8
            if hs : next < sentAt.size then
              sentAt := sentAt.set next (← nowNs) hs
            if ← w.ask.push 0 message then
              pool := pool.set wi { w with queue := w.queue.push next } hw
              next := next + 1
      -- ---- from here as in `step` (RunReplay.lean, the answer loop)
      let mut heard := false
      for wi in [0:pool.size] do
        if hw : wi < pool.size then
          let x := pool[wi]
          if hq : 0 < x.queue.size then
            match ← x.hear.pop with
            | none => pure ()
            | some m =>
              let v := x.queue[0]
              answers := if ha : v < answers.size then answers.set v m.data ha else answers
              arrived := arrived.push v
              pool := if hp : wi < pool.size then pool.set wi { x with queue := Parallel.removeAt x.queue 0 } hp else pool
              heard := true
      -- (an answer is looked for a while before sleeping: waking takes longer than a transaction often does)
      if mode == 0 then
        if !heard && tooLarge.size == 0 then
          for _ in [0:20000] do
            if !heard then
              for x in pool do
                if x.queue.size != 0 && !(← x.hear.isEmpty) then
                  heard := true
      else if mode == 1 then
        if !heard && tooLarge.size == 0 then
          for _ in [0:20000] do
            if heard then
              break
            for x in pool do
              if x.queue.size != 0 && !(← x.hear.isEmpty) then
                heard := true
      else
        if !heard && tooLarge.size == 0 then
          spins := spins + 1
          let mut i := 0
          for _ in [0:20000] do
            if !heard then
              for x in pool do
                if x.queue.size != 0 && !(← x.hear.isEmpty) then
                  heard := true
              if heard then
                seen := seen + 1
                left := left + (20000 - 1 - i)
            i := i + 1
      if !heard && tooLarge.size == 0 then
        -- (every answer ring wakes the same waiter)
        if hp : 0 < pool.size then
          let waiter := pool[0].hear.waiter
          let seq ← waiter.prepare
          let mut quiet := true
          for x in pool do
            if x.queue.size != 0 && !(← x.hear.isEmpty) then
              quiet := false
          if quiet then
            waiter.commit seq 5
            sleeps := sleeps + 1
          else
            waiter.cancel
      -- ---- to here
    let now ← nowNs
    let sent := if hs : t < sentAt.size then sentAt[t] else now
    let d := now - sent
    latency := latency + d
    let b := min (d / 1000).toNat 2000
    if hb : b < buckets.size then
      buckets := buckets.set b (buckets[b] + 1) hb
    if answered != answerOf t.toUInt64 then
      bad := bad + 1
    -- (in any order: with more than one worker, which answer comes first is a matter of timing)
    let mut h : UInt64 := 14695981039346656037
    for x in answered do
      h := (h ^^^ x.toUInt64) * 1099511628211
    sum := sum + h
    taken := taken + 1
  let wall := (← nowNs) - t0
  let cpu := (← cpuUs) - cpu0
  for x in pool do
    let _ ← x.ask.push 1 ByteArray.empty
  -- (the median round trip, to the µs)
  let mut acc := 0
  let mut median := 0
  for hk : k in [0:buckets.size] do
    if acc * 2 < requests && (acc + buckets[k]) * 2 >= requests then
      median := k
    acc := acc + buckets[k]
  let r := requests.toUInt64
  IO.println s!"variant={variant} workers={workers} delay_us={delayUs} requests={requests} ns_per_request={wall / r} mean_rtt_ns={latency / r} median_rtt_us={median} main_cpu_ns_per_request={cpu * 1000 / r} sleeps={sleeps} bad={bad} sum={sum}"
  if mode == 2 then
    IO.println s!"spins={spins} saw_answer={seen} mean_rounds_left_after={if seen == 0 then 0 else left / seen}"
