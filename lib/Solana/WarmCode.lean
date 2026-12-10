import Solana.SbpfBase
import Crypto.XXHash
import Sys

/-!
# Machine code translated before the first block (`leansol replay --warm-code`)

A program's machine code is translated a run at a time, as each run is first reached (`Sbpf.Program.extendAny`):
after a restart, every run again, in the first blocks. With `--shared-code` the runs the processes translated
are in a stretch they share (`Sbpf.Program.translatedAs`), each noted in its table by the instruction it begins
at. The end of a run writes those instructions down for the programs the workers held (`STATE/replay/warm-code.bin`,
with `--live` STATE/live), in the order the runs were made; at the next start (`--warm-programs-fork`, which
registers those programs before the workers are started) the programs are shared out among the workers, each of
which checks its share and translates their runs again, in that order, a step at a time whenever it has nothing
else to do (`stepAhead`), so that the code is made before the transactions that need it come, or in the gaps.

The file is only a hint. What does not read as one (another header or rules, a check that fails, a file cut
short) is none; a program whose version is not the one written down (its keys, `Sbpf.Program.shareKeys`, which
change with an upgrade, or its number of instructions), or that names an instruction that is not one a run can
begin at (past the end, inside a two-word instruction, one the code never carries out), is translated as it
runs, as without the file; no stretch is made for a program before its entry is checked. A run is translated
ahead exactly as it would be when first reached (`extendAny` at that instruction), and in the order they were
made, so that the stretch ends as the run that wrote them left it.

The file: `magic`, `rules`, the number of programs (8 bytes); for each, its address (32 bytes), its two keys,
its number of instructions, the number of runs (8 bytes each), then each run's first instruction (4 bytes);
then a check of all before it (`XXHash.hash64`, 8 bytes).
-/

namespace WarmCode

open Sbpf

/-- What makes a run, as a number: to be changed with the translation's runs (where one begins and ends,
`Jit.trace`), so that a file written under other rules is not taken. -/
def rules : UInt64 := 1

def magic : ByteArray := "warmcod1".toUTF8

/-- One program's runs: its address, its two keys (`Sbpf.Program.shareKeys`), its number of instructions, and
the instructions its runs begin at, in the order they were made. -/
structure Entry where
  id : ByteArray
  h1 : UInt64
  h2 : UInt64
  count : Nat
  pcs : Array Nat
  deriving Inhabited

/-- The file holding `entries`. -/
def encode (entries : Array Entry) : ByteArray := Id.run do
  let mut b := Wire.putU64 (Wire.putU64 (ByteArray.emptyWithCapacity 4096 ++ magic) rules) entries.size.toUInt64
  for e in entries do
    b := Wire.putU64 (Wire.putU64 (Wire.putU64 (Wire.putU64 (b ++ e.id) e.h1) e.h2) e.count.toUInt64) e.pcs.size.toUInt64
    for pc in e.pcs do
      b := Wire.putU32 b pc.toUInt64
  return Wire.putU64 b (XXHash.hash64 b)

/-- The entries the file `b` holds: none if it does not read as one, whole. -/
def decode (b : ByteArray) : Array Entry := Id.run do
  let none : Array Entry := #[]
  if b.size < 32 || b.extract 0 8 != magic || Wire.u64 b 8 != rules then
    return none
  let body := b.size - 8
  if XXHash.hash64 (b.extract 0 body) != Wire.u64 b body then
    return none
  let end_ := body.toUInt64
  let n := Wire.u64 b 16
  if n > end_ / 64 then
    return none
  let mut out : Array Entry := Array.emptyWithCapacity n.toNat
  let mut o : UInt64 := 24
  for _ in [0:n.toNat] do
    if o + 64 > end_ then
      return none
    let id := b.extract o.toNat (o + 32).toNat
    let h1 := Wire.u64 b (o + 32).toNat
    let h2 := Wire.u64 b (o + 40).toNat
    let count := Wire.u64 b (o + 48).toNat
    let runs := Wire.u64 b (o + 56).toNat
    o := o + 64
    if runs > (end_ - o) / 4 then
      return none
    let mut pcs : Array Nat := Array.emptyWithCapacity runs.toNat
    for k in [0:runs.toNat] do
      pcs := pcs.push (Wire.u32 b (o + 4 * k.toUInt64).toNat).toNat
    o := o + 4 * runs
    out := out.push ⟨id, h1, h2, count.toNat, pcs⟩
  return if o == end_ then out else none

/-- Where the stretch processes share for the program registered at `id` is (`translatedAs` finds it so), or 0
if there is none made: only looked for, nothing taken or made. -/
def sharedBase (p : Program) (id : ByteArray) : UInt64 := Id.run do
  let dir := Fast.codeShared p.count.toUInt64
  if dir == 0 || !p.translatable then
    return 0
  let (h1, h2) := p.shareKeys id
  let mut i := h1 % (Jit.sharedEntries - 1) + 1
  for _ in [0:64] do
    let e := dir + 64 * i
    let w := Fast.codeRead e
    if w == 0 then
      return 0
    if w == h1 && Fast.codeRead (e + 8) == h2 then
      return Fast.codeRead (e + 16)
    i := i % (Jit.sharedEntries - 1) + 1
  return 0

/-- The instructions the runs in the stretch at `base` (of `p`) begin at, in the order they were made (by where
each is: a run's place is after those made before it, a multiple of 16). -/
def runsAt (p : Program) (base : UInt64) : Array Nat := Id.run do
  let start := (Jit.startOf p.count).toUInt64
  let fill := Fast.codeRead base
  if base == 0 || fill < start || fill > (Jit.coldOf p.count).toUInt64 then
    return #[]
  -- (for each place a run can be, the instruction + 1 of the run there, 0: none)
  let slots := ((fill - start) / 16 + 1).toNat
  let mut at_ : Array Nat := Array.replicate slots 0
  let mut found : UInt64 := 0
  for k in [0:(p.count + 1) / 2] do
    let word := Fast.codeRead (base + Jit.tableAt.toUInt64 + 8 * k.toUInt64)
    if word != 0 then
      for half in [0:2] do
        let pc := 2 * k + half
        let v := (word >>> (32 * half.toUInt64)) &&& 0xFFFFFFFF
        if v != 0 && pc < p.count then
          let place := v + Jit.tableAt.toUInt64
          if place >= start && place < fill && (place - start) % 16 == 0 then
            let s := ((place - start) / 16).toNat
            if h : s < at_.size then
              at_ := at_.set s (pc + 1)
              found := found + 1
  let mut out : Array Nat := Array.emptyWithCapacity found.toNat
  for v in at_ do
    if v != 0 then
      out := out.push (v - 1)
  return out

/-- Of `keys`, those whose code `m` does not hold: not registered, or registered only as a version
(`Sbpf.Program.deferred`: `replay --main-program-stubs`), which has no code and so no shared stretch to be found
by (`sharedBase`). The end of a run registers these before writing down their entries (`replay --warm-code`). -/
def toRegister (m : Machine) (keys : Array ByteArray) : Array ByteArray := Id.run do
  let mut out : Array ByteArray := Array.emptyWithCapacity keys.size
  for key in keys do
    let i := m.find key
    if h : i < m.programs.size then
      if m.programs[i].isDeferred then
        out := out.push key
    else
      out := out.push key
  return out

/-- `e` for the program `p` registered at `id`, made of what its shared stretch holds (empty `pcs` if none). -/
def entryOf (p : Program) (id : ByteArray) : Entry :=
  let (h1, h2) := p.shareKeys id
  let base := if p.native != 0 then p.native - Jit.entryAt.toUInt64 else sharedBase p id
  let shared := base != 0 && Fast.codeRead (base + Jit.sharedAt.toUInt64) != 0
  ⟨id, h1, h2, p.count, if shared then runsAt p base else #[]⟩

/-- Whether `e` is of `p` registered at `id` as it is now, and names only instructions a run of it can begin at:
within it, at the start of an instruction (not the second word of a two-word one), one the machine code carries
out (`Jit.classOf` below 2), as the code's runs begin when they are translated as they run. -/
def fits (p : Program) (id : ByteArray) (e : Entry) : Bool := Id.run do
  let (h1, h2) := p.shareKeys id
  if e.id != id || e.h1 != h1 || e.h2 != h2 || e.count != p.count || !p.translatable || p.uses == settled then
    return false
  if p.code.size < p.count || p.syscalls.size < p.count || p.calls.size < p.count then
    return false
  -- (where instructions start: 1)
  let mut starts := Sbpf.zeros (ByteArray.emptyWithCapacity p.count) p.count
  let mut pc := 0
  while pc < p.count do
    if hs : pc < starts.size then
      starts := starts.set pc 1 hs
    if h : pc < p.code.size then
      pc := pc + (if p.code[pc] &&& 0xFF == 0x18 then 2 else 1)
    else
      pc := p.count
  for q in e.pcs do
    if q >= p.count || Wire.u8 starts q == 0 then
      return false
    if h : q < p.code.size ∧ q < p.syscalls.size ∧ q < p.calls.size then
      if Jit.classOf p.code[q] q p.count p.syscalls[q] p.calls[q] p.version.toUInt64 >= 2 then
        return false
    else
      return false
  return true

/-- What `ahead` did: the programs whose runs were translated, those whose entry did not fit, the runs
translated, the bytes of machine code their stretches gained, and whether it stopped at the deadline. -/
structure Done where
  programs : UInt64
  refused : UInt64
  runs : UInt64
  bytes : UInt64
  late : Bool

/-- The entries `taken` names shared out among `count` processes: each, in turn, to the one with the fewest runs so
far (a program's runs all to one, so that they are made in the order written down). -/
def shareOut (entries : Array Entry) (taken : Array Nat) (count : Nat) : Array (Array Nat) := Id.run do
  let mut shares : Array (Array Nat) := Array.replicate count #[]
  let mut loads : Array UInt64 := Array.replicate count 0
  for k in taken do
    if hk : k < entries.size then
      let mut least := 0
      let mut leastLoad : UInt64 := 0xFFFFFFFFFFFFFFFF
      for hc : c in [0:loads.size] do
        let l := loads[c]'hc.upper
        if l < leastLoad then
          least := c
          leastLoad := l
      if h1 : least < shares.size then
        shares := shares.set least (shares[least].push k)
      if h2 : least < loads.size then
        loads := loads.set least (leastLoad + entries[k].pcs.size.toUInt64)
  return shares

/-- Of the entries `which` names, those that fit the programs `m` has registered (`fits`), each program given its
stretch (`translatedAs`) if it had none yet: `m` with those, the entries' numbers, and how many were refused. -/
def prepareSome (m : Machine) (entries : Array Entry) (which : Array Nat) : Machine × Array Nat × UInt64 := Id.run do
  let mut machine := m
  let mut taken : Array Nat := Array.emptyWithCapacity which.size
  let mut refused : UInt64 := 0
  for k in which do
    if hk : k < entries.size then
      let e := entries[k]
      if e.pcs.size != 0 then
        let i := machine.find e.id
        if h : i < machine.programs.size then
          let p := machine.programs[i]
          if fits p e.id e then
            let q := if p.native == 0 then p.translatedAs e.id else p
            if q.native != 0 then
              machine := { machine with programs := machine.programs.set i q }
              taken := taken.push k
            else
              refused := refused + 1
          else
            refused := refused + 1
        else
          refused := refused + 1
  return (machine, taken, refused)

/-- `prepareSome` of every entry. -/
def prepare (m : Machine) (entries : Array Entry) : Machine × Array Nat × UInt64 := Id.run do
  let mut all : Array Nat := Array.emptyWithCapacity entries.size
  for hk : k in [0:entries.size] do
    all := all.push k
  return prepareSome m entries all

/-- The entries that name runs of programs `m` has registered, shared out among `count` processes (`shareOut`),
each to check and prepare its own (`prepareSome`). -/
def shareRegistered (m : Machine) (entries : Array Entry) (count : Nat) : Array (Array Nat) × UInt64 := Id.run do
  let mut known : Array Nat := Array.emptyWithCapacity entries.size
  let mut runs : UInt64 := 0
  for hk : k in [0:entries.size] do
    let e := entries[k]'hk.upper
    if e.pcs.size != 0 && m.find e.id < m.programs.size then
      known := known.push k
      runs := runs + e.pcs.size.toUInt64
  return (shareOut entries known count, runs)

/-- The bytes of machine code the stretches of the programs `which` names (of `entries`, registered in `m`) hold. -/
def heldOf (m : Machine) (entries : Array Entry) (which : Array Nat) : UInt64 := Id.run do
  let mut total : UInt64 := 0
  for k in which do
    if hk : k < entries.size then
      let i := m.find entries[k].id
      if h : i < m.programs.size then
        let q := m.programs[i]
        if q.native != 0 then
          total := total + Jit.held (q.native - Jit.entryAt.toUInt64) q.count
  return total

/-- The runs of the entries `which` names translated, each program's in the order written down, until `deadline`
(`Sys.monoMs`): how many, and whether the deadline stopped it. A run that does not fit ends its program's. -/
def translate (m : Machine) (entries : Array Entry) (which : Array Nat) (deadline : UInt64) : IO (UInt64 × Bool) := do
  let mut made : UInt64 := 0
  let mut late := false
  for k in which do
    if late then
      break
    if hk : k < entries.size then
      let e := entries[k]
      let i := m.find e.id
      if h : i < m.programs.size then
        let q := m.programs[i]
        let mut j := 0
        while j < e.pcs.size do
          if j % 64 == 0 && (← Sys.monoMs) >= deadline then
            late := true
            j := e.pcs.size
          else if h2 : j < e.pcs.size then
            if q.extendAny e.pcs[j] then
              made := made + 1
              j := j + 1
            else
              j := e.pcs.size
          else
            j := e.pcs.size
  return (made, late)

/-- The runs `entries` name translated ahead into the programs `m` has registered, here, until `deadline`
(`Sys.monoMs`): `m` with those programs given their stretches (`prepare`), and what was done. -/
def ahead (m : Machine) (entries : Array Entry) (deadline : UInt64) : IO (Machine × Done) := do
  if (← Sys.monoMs) >= deadline then
    return (m, { programs := 0, refused := 0, runs := 0, bytes := 0, late := true })
  let (machine, taken, refused) := prepare m entries
  let before := heldOf machine entries taken
  let (made, late) ← translate machine entries taken deadline
  let after := heldOf machine entries taken
  return (machine, { programs := taken.size.toUInt64, refused := refused, runs := made, bytes := if after > before then after - before else 0, late := late })

/-- Up to `most` more runs of the `k`th of the entries `which` names translated, from its `j`th: where it stopped
(the next entry's start, `k` + 1 and 0, once its runs are done, or one does not fit). A program with no stretch is
left (`prepareSome` gives it one). -/
def translateSome (m : Machine) (entries : Array Entry) (which : Array Nat) (k j most : Nat) : IO (Nat × Nat) := do
  let n := if hk : k < which.size then which[k] else entries.size
  if he : n < entries.size then
    let e := entries[n]
    let i := m.find e.id
    if h : i < m.programs.size then
      let q := m.programs[i]
      if q.native != 0 then
        let mut at_ := j
        let mut left := most
        while left != 0 && at_ < e.pcs.size do
          if h2 : at_ < e.pcs.size then
            if q.extendAny e.pcs[at_] then
              at_ := at_ + 1
            else
              at_ := e.pcs.size
          left := left - 1
        return if at_ < e.pcs.size then (k, at_) else (k + 1, 0)
  return (k + 1, 0)

/-- One step of the work a worker does ahead (`Parallel.workerAhead`) on the entries `which` names, at the `k`th,
its `j`th run: if `ready` is not past `k`, that entry checked and its program given its stretch (`prepareSome`:
none before it is checked), else up to `most` of its runs translated (`translateSome`). The machine, and where it
is now (`k`, `j`, `ready`); `k` = `which.size` once all are done. -/
def stepAhead (m : Machine) (entries : Array Entry) (which : Array Nat) (k j ready most : Nat)
    : IO (Machine × Nat × Nat × Nat) := do
  if k >= which.size then
    return (m, k, j, ready)
  if ready <= k then
    let one := if hk : k < which.size then #[which[k]] else #[]
    let (m2, taken, _) := prepareSome m entries one
    return (m2, (if taken.size == 0 then k + 1 else k), 0, k + 1)
  let (k2, j2) ← translateSome m entries which k j most
  return (m, k2, j2, ready)

end WarmCode
