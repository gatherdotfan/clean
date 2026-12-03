import Solana.Voter
import Solana.VoteGuard

/-! The voting rules on random histories, as a check of the compiler.

The theorems about `Voter` and `VoteGuard` are about the source, as the official Lean toolchain reads
it. The node runs what `leanc` makes of the same source. This test plays thousands of random histories
through both (blocks built on random parents, certificates of every kind for random slots and blocks,
time passing, stake weighed, stalls, restarts from the record on disk), folds every decision into a
digest, and prints it with counts. `tests/run.sh --oracle` (and the CI job "official Lean agrees")
requires the two builds to print the same: the same decisions on every history.

Every vote `Voter` asks to send also goes through `VoteGuard`, as the node does. Those it refuses
are counted: `Voter` keeps to the rules on its own, and the guard only stands behind it. -/

open Voter

/-- xorshift64*: the next state. -/
def mix (s : UInt64) : UInt64 :=
  let a := s ^^^ (s >>> 12)
  let b := a ^^^ (a <<< 25)
  b ^^^ (b >>> 27)

/-- A number below `n` (`n` > 0) from the state `s`. -/
def below (s n : UInt64) : UInt64 := ((s * 0x2545F4914F6CDD1D) >>> 11) % n

/-- 64-bit FNV-1a, a byte at a time. -/
def fnvByte (h : UInt64) (b : UInt8) : UInt64 := (h ^^^ b.toUInt64) * 0x100000001B3

def fnv64 (h v : UInt64) : UInt64 := Id.run do
  let mut x := h
  for i in [0:8] do
    x := fnvByte x ((v >>> (8 * i).toUInt64) &&& 0xFF).toUInt8
  return x

def fnvBytes (h : UInt64) (b : ByteArray) : UInt64 := Id.run do
  let mut x := fnv64 h b.size.toUInt64
  for c in b do
    x := fnvByte x c
  return x

/-- Block `variant` of `slot`: its id says which. -/
def blockOf (slot variant : UInt64) : Block :=
  ⟨slot, Wire.putU64 (Wire.putU64 ByteArray.empty slot) variant ++ Fast.zeroed 16 16⟩

/-- What a scenario has come to: the digest, the counts of each kind of act (index = kind; 20 and 21
at 6 and 7), the votes the guard refused, and the events played. -/
structure Seen where
  digest : UInt64
  acts : Array Nat
  refused : Nat
  events : Nat

def Seen.empty : Seen := ⟨0xCBF29CE484222325, Array.replicate 8 0, 0, 0⟩

/-- The acts a state asks for, into the digest and through the guard. -/
def take (t : Seen) (g : VoteGuard.Guard) (acts : Array Act) : Seen × VoteGuard.Guard := Id.run do
  let mut d := t.digest
  let mut counts := t.acts
  let mut refused := t.refused
  let mut guard := g
  for a in acts do
    d := fnvBytes (fnv64 (fnvByte d a.kind) a.slot) a.id
    let at_ := if a.kind == 20 then 6 else if a.kind == 21 then 7 else a.kind.toNat
    if at_ < counts.size then
      counts := counts.set! at_ (counts[at_]! + 1)
    if a.kind >= 1 && a.kind <= 5 then
      let (next, ok) := guard.admit ⟨a.kind, a.slot, a.id⟩
      guard := next
      if !ok then
        refused := refused + 1
    else if a.kind == 20 then
      guard := guard.prune a.slot
  return ({ t with digest := d, acts := counts, refused := refused }, guard)

/-- One random history of `events` events from `seed`. -/
def scenario (seed0 : UInt64) (events : Nat) (t0 : Seen) : Seen := Id.run do
  let mut s := mix (seed0 * 0x9E3779B97F4A7C15 + 1)
  let root := blockOf 400 0
  let mut now : UInt64 := 1000
  let mut st := start root 400 now
  let mut guard : VoteGuard.Guard := ⟨root.slot, Array.emptyWithCapacity 32⟩
  let mut known : Array Block := #[root]
  let mut tip := root
  let mut t := t0
  let (t1, g1) := take t guard st.acts
  t := t1
  guard := g1
  st := { st with acts := Array.emptyWithCapacity 8 }
  for _ in [0:events] do
    s := mix s
    let what := below s 100
    s := mix s
    now := now + below s 40
    s := mix s
    let r1 := s
    s := mix s
    let r2 := s
    s := mix s
    let r3 := s
    if what < 30 then
      -- the next block of the chain an honest leader builds, now and then a slot later
      let slot := tip.slot + 1 + (if below r1 8 == 0 then 1 else 0)
      let b := blockOf slot 0
      st := st.block b tip now
      tip := b
      if !(among known b) then
        known := known.push b
    else if what < 40 then
      -- a block of another fork, built on a block of an earlier slot that is known (one of the last few)
      let slot := st.root + 1 + below r1 12
      let b := blockOf slot (below r2 3)
      let mut candidates : Array Block := Array.emptyWithCapacity 8
      for k in known do
        if k.slot < slot then
          candidates := candidates.push k
      let parent := if candidates.size == 0 then root
        else candidates[candidates.size - 1 - (below r3 (min 6 candidates.size).toUInt64).toNat]!
      st := st.block b parent now
      if !(among known b) then
        known := known.push b
    else if what < 66 then
      -- a certificate for one of the last blocks known: notarized, final at once, notarized as a fallback, final
      let b := known[known.size - 1 - (below r1 (min 8 known.size).toUInt64).toNat]!
      let pick := below r2 6
      let kind : UInt8 := if pick < 3 then 9 else if pick == 3 then 8 else if pick == 4 then 10 else 7
      st := st.certificate kind b.slot (if kind == 7 then ByteArray.empty else b.id) now
    else if what < 72 then
      -- a certificate: final (7), final at once (8), notarized (9), notarized as a fallback (10), skipped (11)
      let kind : UInt8 := 7 + (below r1 5).toUInt8
      let slot := st.root + 1 + below r2 12
      let id := if kind == 7 || kind == 11 then ByteArray.empty else (blockOf slot (below r3 3)).id
      st := st.certificate kind slot id now
    else if what < 84 then
      -- time passes
      now := now + below r1 500
      st := st.tick now
    else if what < 92 then
      -- the stake that voted in a slot, as the pool counts it
      let slot := st.root + 1 + below r1 8
      let total := 100 + below r2 50
      let notar : Array (ByteArray × UInt64) := #[((blockOf slot (below r3 3)).id, below (mix r3) 70),
        ((blockOf slot (below r2 3)).id, below (mix r2) 40)]
      st := st.weigh slot notar (below (mix r1) 60) total
    else if what < 95 then
      -- nothing final for a while
      st := st.stall st.root
    else if what < 98 then
      -- what would be sent again
      let (t2, g2) := take t guard (st.cast st.root)
      t := t2
      guard := g2
    else
      -- a restart: from the root, with the record of the votes cast put back
      let record := st.record
      let (t2, g2) := take t guard st.acts
      t := t2
      guard := g2
      st := (start ⟨st.root, st.rootId⟩ 400 now).recall record
      tip := if tip.slot > st.root then tip else ⟨st.root, st.rootId⟩
    let (t2, g2) := take t guard st.acts
    t := { t2 with events := t2.events + 1 }
    guard := g2
    st := { st with acts := Array.emptyWithCapacity 8 }
  return { t with digest := fnv64 (fnv64 t.digest st.root) st.highest }

def summary (t : Seen) : String :=
  s!"{t.events} events; votes: {t.acts[1]!} notarize, {t.acts[2]!} final, {t.acts[3]!} skip, {t.acts[4]!} notarize-fallback, {t.acts[5]!} skip-fallback; {t.acts[6]!} roots, {t.acts[7]!} blocks fetched; refused by the guard: {t.refused}; digest {t.digest}"

def main : IO Unit := do
  let mut t := Seen.empty
  for k in [0:1000] do
    t := scenario k.toUInt64 100 t
    if (k + 1) % 250 == 0 then
      IO.println s!"after {k + 1} histories: {summary t}"
