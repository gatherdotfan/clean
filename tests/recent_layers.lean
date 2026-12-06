import RunReplay

open RunReplay

namespace RunReplay

def bump (p : UInt64) : IO Unit := do
  Mem.store64 p ((← Mem.load64 p) + 1)

def pushed (layer : Held) : Held := layer.seal

/-- The exhaustive newest-first lookup before the filter. -/
def linearRecent (w : World) (key : ByteArray) : Option Sbpf.Account := Id.run do
  let at_ := w.top.find key
  if h : at_ < w.top.accounts.size then
    return some w.top.accounts[at_]
  for hk : k in [0:w.below.size] do
    have : k < w.below.size := hk.upper
    let l := w.below[w.below.size - 1 - k]'(by omega)
    let at_ := l.find key
    if h : at_ < l.accounts.size then
      return some l.accounts[at_]
  let at_ := w.held.find key
  if h : at_ < w.held.accounts.size then
    return some w.held.accounts[at_]
  return none

-- fixture instrumentation

end RunReplay

def equalAccount (a b : Option Sbpf.Account) : Bool :=
  match a, b with
  | none, none => true
  | some x, some y => x.key == y.key && AccountCache.same x y
  | _, _ => false

def check (w : World) (keys : Array ByteArray) (p : UInt64) : IO Unit := do
  for k in keys do
    let old := linearRecent w k
    let now := w.recent k
    if !equalAccount old now then
      IO.eprintln s!"layered lookups differ on {Hex.encode k}"
      Sys.exit 1
    bump (p + 32)

def next (s : UInt64) : UInt64 :=
  let a := s ^^^ (s <<< 13)
  let b := a ^^^ (a >>> 7)
  b ^^^ (b <<< 17)

def account (key : ByteArray) (seed balance : UInt64) : Sbpf.Account :=
  ⟨key, Sha256.hash (Wire.putU64 ByteArray.empty seed), balance, Wire.putU64 ByteArray.empty seed, seed % 2 == 0⟩

def ensure (ok : Bool) (why : String) : IO Unit := do
  if !ok then
    IO.eprintln why
    Sys.exit 1

def main : IO Unit := do
  let dir ← if (← Sys.argc) > 1 then Sys.arg 1 else pure "build/tests/recent-layers"
  Sys.mkdir dir
  let log ← Accounts.Shard.create dir 0 7
  let mut w : World := ⟨#[], #[log], Held.empty 16, #[], Held.empty 16, ByteArray.empty, AccountCache.off, Held.empty 1⟩
  let mut keys : Array ByteArray := #[]
  -- Pairs collide on both the Held slot and filter bits but have distinct full keys.
  for i in [0:80] do
    let hash := Sha256.hash (Wire.putU64 ByteArray.empty (i / 2).toUInt64)
    keys := keys.push (Wire.putU64 ByteArray.empty i.toUInt64 ++ hash.extract 8 32)
  let p ← Sys.mapMemory 4096
  let mut seed : UInt64 := 0x9E3779B97F4A7C15
  check w keys p
  let k := keys[0]!
  let live := account k 111 19
  let deleted := account k 222 0
  w := w.keep live true
  check w keys p
  w := w.settle w.top
  w := { w with top := Held.empty 16 }
  check w keys p
  w := w.keep deleted true
  check w keys p
  w := { w with
    below := w.below.push (pushed w.top),
    top := Held.empty 16 }
  ensure (equalAccount (some deleted) (w.recent k)) "a deletion must shadow the live account"
  check w keys p
  -- Dropping this fork must uncover the older value. Its sibling still sees the deletion.
  let dropped := { w with below := w.below.pop }
  ensure (equalAccount (some live) (dropped.recent k)) "dropped layer still visible"
  check dropped keys p
  check w keys p
  -- The answer from a sealed layer that later gains a key, or an unfiltered layer.
  let extra := account keys[1]! 333 7
  let extended := (pushed w.top).keep extra true ByteArray.empty
  let raw := (Held.empty 16).keep live true ByteArray.empty
  check { w with below := #[extended, raw] } keys p
  for round in [0:28] do
    seed := next seed
    let writes := 3 + (seed % 10).toNat
    for _ in [0:writes] do
      seed := next seed
      -- Only the first 64 keys can be written. The rest always exercise misses.
      let key := keys[(seed % 64).toNat]!
      seed := next seed
      w := w.keep (account key seed (if seed % 4 == 0 then 0 else seed)) true
      check w keys p
    w := { w with
      below := w.below.push (pushed w.top),
      top := Held.empty 16 }
    check w keys p
    if round % 3 == 2 then
      check { w with below := w.below.pop } keys p
      let before := w
      if h : 0 < w.below.size then
        w := w.settle w.below[0]
      let mut rest : Array Held := #[]
      for h : i in [1:w.below.size] do
        rest := rest.push (w.below[i]'h.upper)
      w := { w with below := rest }
      for key in keys do
        ensure (equalAccount (before.recent key) (w.recent key)) "fold changed a recent lookup"
      check w keys p
    if round % 5 == 4 then
      let before := w
      w ← w.save (1 + round.toUInt64)
      ensure (w.held.accounts.size > 0 && w.held.kept == w.held.accounts.size) "save did not retain held"
      for key in keys do
        ensure (equalAccount (before.recent key) (w.recent key)) "save changed a recent lookup"
      check w keys p
  IO.println "all layered account lookups matched"
  -- fixture report
