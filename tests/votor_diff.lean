import Solana.Voter

/-! `Voter` against Agave's votor, on the same events.

`tests/votor/agave.txt` holds scenarios as Agave's votor 4.3.2 played them: 27 written by hand and 300
random ones (`make votor-diff` makes the trace again from Agave's own code, through `tests/votor-diff`,
requires it to come out the same, and plays thousands more). Each step is an event as `Voter` takes it
(`start` with the slot time, a block `B`, a certificate `C`, the stake of a slot `W`, a standstill `X`,
a tick `T`), the stake told again after each vote of this validator's own (`+W`), and what Agave did in
the step (`=`): the votes it cast and the root it took. This test plays the events to `Voter` and
compares, step by step, the votes it casts and the roots it takes with Agave's. Where they differ, the
scenario is listed with the first step that differs and played no further (what follows depends on the
votes cast). A difference is a bug unless it is one of the departures the README names; on these
scenarios there is none. In the random run, `end N` gives the generator's step count for the
scenario and `expect N` gives the number of scenarios requested by the caller. -/

open Voter

def traceFile : String := "tests/votor/agave.txt"

/-- Block `variant` of `slot`, as the harness names it: `slot ‖ variant ‖ 0^16`; slot 0's is the zero id. -/
def blockOf (slot variant : UInt64) : Block :=
  ⟨slot, Wire.putU64 (Wire.putU64 ByteArray.empty slot) variant ++ Fast.zeroed 16 16⟩

def variantOf (id : ByteArray) : UInt64 := if id.size == 32 then Wire.u64 id 8 else 0

/-- A vote or a root as a number, to sort and compare: kind, slot, the block's variant. -/
def key (kind : UInt8) (slot variant : UInt64) : UInt64 := (kind.toUInt64 <<< 56) ||| (slot <<< 8) ||| (variant &&& 0xFF)

def keyOf (a : Act) : UInt64 := key a.kind a.slot (if a.kind == 1 || a.kind == 4 || a.kind == 20 then variantOf a.id else 0)

/-- A vote or a root as the trace writes it: `kind/slot`, `kind/slot/variant`, `R/slot/variant`. -/
def text (k : UInt64) : String :=
  let kind := k >>> 56
  let slot := (k >>> 8) &&& 0xFFFFFFFFFFFF
  if kind == 20 then s!"R/{slot}/{k &&& 0xFF}"
  else if kind == 1 || kind == 4 then s!"{kind}/{slot}/{k &&& 0xFF}"
  else s!"{kind}/{slot}"

/-- The number of a trace's `kind/slot[/variant]` or `R/slot/variant`. -/
def parseKey (x : String) : UInt64 := Id.run do
  let b := x.toUTF8
  let mut parts : Array UInt64 := #[0]
  for c in b do
    if c == 47 then
      parts := parts.push 0
    else if c == 82 then
      parts := parts.set! (parts.size - 1) 20
    else
      parts := parts.set! (parts.size - 1) (parts[parts.size - 1]! * 10 + (c - 48).toUInt64)
  return key parts[0]!.toUInt8 parts[1]! (if parts.size > 2 then parts[2]! else 0)

/-- The lines of a file, each split at spaces. -/
def words (b : ByteArray) : Array (Array String) := Id.run do
  let mut out : Array (Array String) := Array.emptyWithCapacity 1024
  let mut line : Array String := Array.emptyWithCapacity 8
  let mut start := 0
  for i in [0:b.size + 1] do
    let c : UInt8 := if i < b.size then b[i]! else 10
    if c == 32 || c == 10 then
      if i > start then
        line := line.push (String.fromUTF8! (b.extract start i))
      start := i + 1
      if c == 10 then
        if line.size != 0 then
          out := out.push line
        line := Array.emptyWithCapacity 8
  return out

/-- The words of a line from the `i`-th on. -/
def after (w : Array String) (i : Nat) : Array String := Id.run do
  let mut out : Array String := Array.emptyWithCapacity w.size
  for k in [i:w.size] do
    out := out.push w[k]!
  return out

def num (w : Array String) (i : Nat) : UInt64 := (w[i]!.toNat!).toUInt64

def insertSorted (xs : Array UInt64) (x : UInt64) : Array UInt64 := Id.run do
  let mut out : Array UInt64 := Array.emptyWithCapacity (xs.size + 1)
  let mut placed := false
  for y in xs do
    if !placed && x < y then
      out := out.push x
      placed := true
    out := out.push y
  if !placed then
    out := out.push x
  return out

def same (a b : Array UInt64) : Bool := Id.run do
  if a.size != b.size then
    return false
  for i in [0:a.size] do
    if a[i]! != b[i]! then
      return false
  return true

def texts (xs : Array UInt64) : String := Id.run do
  let mut s := ""
  for x in xs do
    s := if s.isEmpty then text x else s ++ " " ++ text x
  return s

def joined (xs : Array String) : String := Id.run do
  let mut s := ""
  for x in xs do
    s := if s.isEmpty then x else s ++ " " ++ x
  return s

/-- One event of the trace, to `Voter`. -/
def weighed (st : State) (w : Array String) : State := Id.run do
  let slot := num w 1
  let mut notar : Array (ByteArray × UInt64) := Array.emptyWithCapacity 2
  for k in [0:(num w 4).toNat] do
    notar := notar.push ((blockOf slot (num w (5 + 2 * k))).id, num w (6 + 2 * k))
  return st.weigh slot notar (num w 3) (num w 2)

def play (st : State) (now : UInt64) (w : Array String) : State :=
  let e := w[0]!
  if e == "start" then start (blockOf 0 0) (num w 2) now
  else if e == "B" then st.block (blockOf (num w 1) (num w 2)) (blockOf (num w 3) (num w 4)) now
  else if e == "C" then st.certificate (num w 1).toUInt8 (num w 2) (blockOf (num w 2) (num w 3)).id now
  else if e == "W" || e == "+W" then weighed st w
  else if e == "X" then st.stall (num w 1)
  else if e == "T" then st.tick now
  else st

structure Tally where
  scenarios : Nat := 0
  steps : Nat := 0
  votes : Nat := 0
  roots : Nat := 0
  differing : Array String := #[]

def main : IO Unit := do
  let lines := words (← IO.FS.readBinFile traceFile)
  let mut t : Tally := {}
  let mut name := ""
  let mut st : State := start (blockOf 0 0) 400 0
  let mut now : UInt64 := 0
  let mut seen := 0
  let mut event : Array String := #[]
  let mut off := false
  let mut stepsAtStart := 0
  let mut comparedScenarios := 0
  let mut completed := 0
  for w in lines do
    if w[0]! == "expect" then
      let requested := (num w 1).toNat
      if completed != requested || t.scenarios != requested then
        IO.println s!"incomplete voting trace: completed {completed} of {requested} requested scenarios"
        IO.Process.exit 1
    else if w[0]! == "S" then
      stepsAtStart := t.steps
      event := #[]
      t := { t with scenarios := t.scenarios + 1 }
      name := joined (after w 1)
      off := false
      seen := 0
    else if w[0]! == "end" then
      let count := t.steps - stepsAtStart
      if completed + 1 != t.scenarios || (!off && (count == 0 || count != (num w 1).toNat)) then
        IO.println s!"incomplete voting scenario {name}: steps compared {count}, expected {w[1]!}"
        IO.Process.exit 1
      completed := completed + 1
    else if off then
      continue
    else if w[0]! == "=" then
      if t.scenarios == 0 || event.isEmpty then
        IO.println "incomplete voting trace: comparison without an event"
        IO.Process.exit 1
      if t.steps == stepsAtStart then
        comparedScenarios := comparedScenarios + 1
      let mut ours : Array UInt64 := #[]
      let mut roots := 0
      for k in [seen:st.acts.size] do
        let a := st.acts[k]!
        if a.kind != 21 then
          ours := insertSorted ours (keyOf a)
        if a.kind == 20 then
          roots := roots + 1
      seen := st.acts.size
      let mut agave : Array UInt64 := #[]
      for k in [1:w.size] do
        agave := insertSorted agave (parseKey w[k]!)
      if same agave ours then
        t := { t with steps := t.steps + 1, votes := t.votes + agave.size - roots, roots := t.roots + roots }
      else
        t := { t with differing := t.differing.push s!"{name}: at \"{joined event}\" Agave [{texts agave}], Voter [{texts ours}]" }
        off := true
      event := #[]
    else
      if w[0]! != "+W" then
        event := w
      if w[0]! == "T" || w[0]! == "start" then
        now := num w 1
      st := play st now w
  if comparedScenarios == 0 || comparedScenarios != t.scenarios then
    IO.println s!"incomplete voting trace: scenarios with comparisons {comparedScenarios} of {t.scenarios}"
    IO.Process.exit 1
  IO.println s!"scenarios: {t.scenarios}"
  IO.println s!"steps compared: {t.steps}"
  IO.println s!"votes the same: {t.votes}, roots the same: {t.roots}"
  IO.println s!"scenarios that differ: {t.differing.size}"
  for d in t.differing do
    IO.println s!"  {d}"
