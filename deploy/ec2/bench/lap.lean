import RunReplay

/-! What a phase lap costs (`RunReplay.Phase.lap`, which `step` makes three to five times a transaction): its
clock reading (`Sys.nowUs`), its page-fault count (`Sys.majorFaults`), and the two together; and the other
clocks (`Sys.wallUs`, `Sys.monoMs`, `Sys.nowMs`).

    lap [N [WHAT]]      (defaults 200000 all)

Each is called N times in a row; prints nanoseconds per call. WHAT is `all`, or one of `nowUs`,
`majorFaults`, `lap`, `wallUs`, `monoMs`, `nowMs` to time that alone (for `perf stat`).

Before timing it checks that the clocks read what the system call reads: N times, a reading of each falls
between two made by the system call itself (`clock_gettime`, the monotonic clock for `nowUs` and `monoMs`,
the wall clock for `wallUs` and `nowMs`), and `monoMs` starts above 2^32 ms. It prints `agree true` if so. -/

/-- `d` nanoseconds over `n` calls, per call, to a tenth. -/
def per (d : UInt64) (n : Nat) : String :=
  let x := d * 10 / (if n == 0 then 1 else n.toUInt64)
  s!"{x / 10}.{x % 10}"

/-- Clock `id` by the system call, in nanoseconds. -/
def raw (id : UInt64) : IO UInt64 := do
  let ts := Sys.scratch 16
  let p := Unsafe.addr ts + 24
  let _ ← Sys.syscall 228 id p 0 0 0 0
  return (← Mem.load64 p) * 1000000000 + (← Mem.load64 (p + 8))

/-- Whether every reading of the clocks falls between two of the system call's, `n` times each. -/
def agree (n : Nat) : IO Bool := do
  let mut ok := true
  for _ in [0:n] do
    let a ← raw 1
    let us ← Sys.nowUs
    let ms ← Sys.monoMs
    let b ← raw 1
    let wa ← raw 0
    let wus ← Sys.wallUs
    let wms ← Sys.nowMs
    let wb ← raw 0
    if !(a / 1000 <= us && us <= b / 1000) then
      ok := false
    if !(a / 1000000 + 0x100000000 <= ms && ms <= b / 1000000 + 0x100000000) then
      ok := false
    if !(wa / 1000 <= wus && wus <= wb / 1000 && wa / 1000000 <= wms && wms <= wb / 1000000) then
      ok := false
  return ok

def main : IO Unit := do
  let argc ← Sys.argc
  let n := if argc > 1 then (← Sys.arg 1).toNat! else 200000
  let what := if argc > 2 then ← Sys.arg 2 else "all"
  if what == "all" then
    IO.println s!"agree {← agree n}"
  let mut sink : UInt64 := 0
  let mut line := ""
  if what == "all" || what == "nowUs" then
    let t0 ← raw 1
    for _ in [0:n] do
      sink := sink + (← Sys.nowUs)
    line := line ++ s!"nowUs {per ((← raw 1) - t0) n} ns  "
  if what == "all" || what == "majorFaults" then
    let t0 ← raw 1
    for _ in [0:n] do
      sink := sink + (← Sys.majorFaults)
    line := line ++ s!"majorFaults {per ((← raw 1) - t0) n} ns  "
  if what == "all" || what == "lap" then
    -- (cycling through the per-transaction phases, as `step` does)
    let mut us ← RunReplay.Phase.start
    let t0 ← raw 1
    for k in [0:n] do
      us ← RunReplay.Phase.lap us (3 + k % 6)
    line := line ++ s!"lap {per ((← raw 1) - t0) n} ns  "
    sink := sink + RunReplay.Phase.total us
  if what == "all" || what == "wallUs" then
    let t0 ← raw 1
    for _ in [0:n] do
      sink := sink + (← Sys.wallUs)
    line := line ++ s!"wallUs {per ((← raw 1) - t0) n} ns  "
  if what == "all" || what == "monoMs" then
    let t0 ← raw 1
    for _ in [0:n] do
      sink := sink + (← Sys.monoMs)
    line := line ++ s!"monoMs {per ((← raw 1) - t0) n} ns  "
  if what == "all" || what == "nowMs" then
    let t0 ← raw 1
    for _ in [0:n] do
      sink := sink + (← Sys.nowMs)
    line := line ++ s!"nowMs {per ((← raw 1) - t0) n} ns  "
  IO.println s!"{line}(sink {sink % 7})"
