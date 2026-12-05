import Sys
import Solana.SbpfBase
import Encoding.Base58

/-! What finding the caller's views costs in a call from one program to another (`Sbpf.checkViews`, which
asks `Sbpf.placeIn` where the runtime laid out each account the callee is given), by how many accounts
the caller holds, and whether the places found are still the same.

    cpi [ROUNDS] [WHAT]

A caller holding N accounts (N = 4, 16, 32, 64), in the aligned layout and in the packed one (the first
loader's), with the input laid out by `Sbpf.zonesOf` as `Sbpf.run` lays it out, for accounts of mainnet
sizes (system accounts, token accounts, mints, pools of a few KiB). A call is what `checkViews` asks for a
callee given every account the caller holds: `placeIn` once for each, in order. Also: only the last
account (`last`), and a caller whose accounts come in repeated pairs (`pairs`, half of N distinct).

First the check: for each layout, for every index from 0 to past the largest named (so absent ones too),
and in callers with accounts repeated, out of order, or with indexes past 256, `placeIn` must give what
`placeInRef`, the search as it was (a prefix check of every position before), gives: the same four
addresses, or none. Prints a digest of all of them, to compare two builds by, and stops if anything differs.

Then the timing: ROUNDS (default 20000) calls of each kind. Prints nanoseconds per call. WHAT is `all` (the
default), or one case (`aligned-4`, `packed-pairs-64`, `aligned-last-16`, ...) to time it alone without the
check (for `perf stat`: the difference between two values of ROUNDS gives the instructions per call), or
`none` to time nothing. -/

namespace Sbpf

/-- `placeIn` as it was: an account's first reference found by asking `isRepeat` of every one before it. -/
def placeInRef (input : Input) (callerMetas : Array Meta) (index original : Nat) (packed : Bool) : Option (UInt64 × UInt64 × UInt64 × UInt64) := Id.run do
  let mut k := 0
  for hi : i in [0:callerMetas.size] do
    if !(isRepeat callerMetas i) then
      if (callerMetas[i]'(hi.upper)).index == index then
        if h : 4 * k < input.zones.size then
          let data := inputStart + input.zones[4 * k]'h
          return if packed then some (data - 48, data + original.toUInt64, data - 16, data)
            else some (data - 80, data - 48, data - 16, data)
        return none
      k := k + 1
  return none

end Sbpf

def key (n : Nat) : ByteArray := Sha256.hash (Wire.putU64 ByteArray.empty n.toUInt64)

/-- Mainnet-sized accounts: system accounts (no data), token accounts (165), mints (82), a pool or two. -/
def accounts (n : Nat) : Array Sbpf.Account := Id.run do
  let sizes : Array Nat := #[0, 165, 165, 82, 165, 0, 752, 165, 3200, 165, 82, 0, 165, 1544, 165, 165]
  let mut out : Array Sbpf.Account := Array.emptyWithCapacity n
  for i in [0:n] do
    out := out.push ⟨key i, key 1000, 2039280, Sbpf.zeros ByteArray.empty sizes[i % 16]!, false⟩
  return out

def metasOf (indexes : Array Nat) : Array Sbpf.Meta := Id.run do
  let mut out : Array Sbpf.Meta := Array.emptyWithCapacity indexes.size
  for x in indexes do
    out := out.push ⟨x, x == 0, x % 3 != 2⟩
  return out

/-- A caller layout: its references, the input laid out for them, and the queries a call makes. -/
structure Layout where
  name : String
  metas : Array Sbpf.Meta
  input : Sbpf.Input
  packed : Bool
  queries : Array Nat
  originals : Array Nat

def layoutOf (name : String) (all : Array Sbpf.Account) (indexes queries : Array Nat) (packed : Bool) : Layout := Id.run do
  let metas := metasOf indexes
  let zones := Sbpf.zonesOf all metas (Sbpf.repeats metas) (key 1000) packed
  let mut originals : Array Nat := Array.emptyWithCapacity queries.size
  for q in queries do
    originals := originals.push (Sbpf.accountOf all q).data.size
  return ⟨name, metas, ⟨1000000, zones⟩, packed, queries, originals⟩

/-- `0, 1, ..., n - 1`. -/
def upTo (n : Nat) : Array Nat := Id.run do
  let mut out : Array Nat := Array.emptyWithCapacity n
  for i in [0:n] do
    out := out.push i
  return out

/-- Each index twice in a row, `n` references in all. -/
def pairs (n : Nat) : Array Nat := Id.run do
  let mut out : Array Nat := Array.emptyWithCapacity n
  for i in [0:n / 2] do
    out := (out.push i).push i
  return out

/-- The distinct indexes of `xs`, in order of first appearance. -/
def distinct (xs : Array Nat) : Array Nat := Id.run do
  let mut out : Array Nat := Array.emptyWithCapacity xs.size
  for x in xs do
    let mut seen := false
    for y in out do
      if y == x then
        seen := true
    if !seen then
      out := out.push x
  return out

def timed : Array Layout := Id.run do
  let all := accounts 300
  let mut out : Array Layout := Array.emptyWithCapacity 16
  for n in #[4, 16, 32, 64] do
    out := out.push (layoutOf s!"aligned-{n}" all (upTo n) (upTo n) false)
    out := out.push (layoutOf s!"aligned-last-{n}" all (upTo n) #[n - 1] false)
    out := out.push (layoutOf s!"packed-{n}" all (upTo n) (upTo n) true)
    out := out.push (layoutOf s!"packed-pairs-{n}" all (pairs n) (distinct (pairs n)) true)
  return out

def bytesOf (r : Option (UInt64 × UInt64 × UInt64 × UInt64)) : ByteArray :=
  match r with
  | none => ByteArray.empty.push 0
  | some (a, b, c, d) => Wire.putU64 (Wire.putU64 (Wire.putU64 (Wire.putU64 (ByteArray.empty.push 1) a) b) c) d

def main : IO Unit := do
  let rounds := if (← Sys.argc) > 1 then (← Sys.arg 1).toNat! else 20000
  let what := if (← Sys.argc) > 2 then ← Sys.arg 2 else "all"
  let layouts := timed
  if what == "all" then
    let all := accounts 300
    -- more callers for the check: out of order, repeated far apart, a program among them, indexes past 256
    let mut shuffled : Array Nat := Array.emptyWithCapacity 64
    for i in [0:64] do
      shuffled := shuffled.push ((i * 37 + 11) % 64)
    let mut mixed : Array Nat := Array.emptyWithCapacity 80
    for i in [0:80] do
      mixed := mixed.push ((i * 13) % 29 + (if i % 7 == 0 then 250 else 0))
    let wide : Array Nat := #[3, 270, 5, 299, 270, 3, 64, 128, 192, 255, 256, 257, 63, 65, 127, 129, 191, 193, 0, 299]
    let mut checks : Array Layout := layouts
    for packed in #[false, true] do
      for xs in #[shuffled, mixed, wide, #[7, 7, 7, 7], #[2, 1, 2, 1, 0, 0], #[], pairs 128, upTo 128, upTo 255] do
        checks := checks.push (layoutOf "check" all xs (upTo 305) packed)
    let mut digest := Sha256.hash ByteArray.empty
    let mut checked := 0
    for l in checks do
      for x in upTo 305 do
        for original in #[0, 165, 10240] do
          let got := bytesOf (Sbpf.placeIn l.input l.metas x original l.packed)
          if got != bytesOf (Sbpf.placeInRef l.input l.metas x original l.packed) then
            IO.println s!"DIFFERS from the reference: {l.name}, index {x}"
            IO.Process.exit 1
          digest := Sha256.hash (digest ++ got)
          checked := checked + 1
    IO.println s!"{checked} places equal to the reference; digest {Base58.encode digest}"
  -- the timing
  let mut line := ""
  let mut sink : UInt64 := 0
  for l in layouts do
    if what == "all" || what == l.name then
      let t0 ← Sys.nowUs
      for _ in [0:rounds] do
        for hq : q in [0:l.queries.size] do
          match Sbpf.placeIn l.input l.metas (l.queries[q]'hq.upper) (if h : q < l.originals.size then l.originals[q] else 0) l.packed with
          | none => sink := sink + 1
          | some (a, _, _, _) => sink := sink + a
      let t1 ← Sys.nowUs
      line := line ++ s!"{l.name}={(t1 - t0).toNat * 1000 / rounds} "
  IO.println s!"{line}ns_per_call rounds={rounds} sink={sink}"
