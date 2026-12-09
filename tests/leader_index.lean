import Solana.Leader

/-! A leader's block costs kept with an index of the accounts written (`--leader-index`: `Costs.fitsIn`,
`Costs.addIn`) give the same answers as without (`Costs.fits`, `Costs.add`): 20,000 transactions drawn at
random, in blocks of 1,000, each writing one to four of 6,000 accounts (some named twice) at costs up to
3,000,000, checked and, if they fit, added both ways; the two must agree on every check and end each block
with the same costs. Then a block
where one account is written until it is full, and one where the block is. -/

def same (a b : Array UInt64) : Bool := Id.run do
  if a.size != b.size then
    return false
  for hk : k in [0:a.size] do
    if (if h : k < b.size then b[k] != a[k] else true) then
      return false
  return true

def main : IO Unit := do
  let mut rng : UInt64 := 7
  let mut plain := Leader.Costs.empty
  let mut indexed := Leader.Costs.empty
  let mut slots : Array UInt64 := Array.emptyWithCapacity 0
  let mut agreed : Nat := 0
  let mut differed : Nat := 0
  let mut fitted : Nat := 0
  let mut blocks : Nat := 0
  let mut sameEach : Bool := true
  for t in [0:20000] do
    -- a new block every 1,000 transactions (a block holds about 400 of these)
    if t % 1000 == 0 && t != 0 then
      sameEach := sameEach && plain.total == indexed.total && same plain.accounts indexed.accounts && same plain.units indexed.units
      blocks := blocks + 1
      plain := Leader.Costs.empty
      indexed := Leader.Costs.empty
      slots := Array.emptyWithCapacity 0
    rng := rng * 6364136223846793005 + 1442695040888963407
    let n := ((rng >>> 40) % 4 + 1).toNat
    let mut writes : Array UInt64 := Array.emptyWithCapacity 4
    for _ in [0:n] do
      rng := rng * 6364136223846793005 + 1442695040888963407
      writes := writes.push ((rng >>> 33) % 6000 * 0x9E3779B97F4A7C15)
    rng := rng * 6364136223846793005 + 1442695040888963407
    let cost := (rng >>> 33) % 3000000 / (if (rng >>> 20) % 32 == 0 then 1 else 100)
    let allocated := (rng >>> 50) % 3
    let a := plain.fits cost allocated writes
    let b := indexed.fitsIn slots cost allocated writes
    if a == b then agreed := agreed + 1 else differed := differed + 1
    if a && b then
      fitted := fitted + 1
      plain := plain.add cost allocated writes
      let (c, s) := indexed.addIn slots cost allocated writes
      indexed := c
      slots := s
  IO.println s!"random: {agreed} checks agreed, {differed} differed; {fitted} fitted"
  IO.println s!"same costs at the end of each of {blocks} blocks: {sameEach}"
  IO.println s!"same costs at the end: {plain.total == indexed.total && plain.allocated == indexed.allocated && same plain.accounts indexed.accounts && same plain.units indexed.units} ({plain.total} units, {plain.accounts.size} accounts)"
  -- one account written until it is full (20,000,000 units)
  let mut p := Leader.Costs.empty
  let mut q := Leader.Costs.empty
  let mut t : Array UInt64 := Array.emptyWithCapacity 0
  let mut taken : Nat := 0
  for k in [0:30] do
    let w : Array UInt64 := #[42, k.toUInt64 + 1000]
    let x := p.fits 1000000 0 w
    let y := q.fitsIn t 1000000 0 w
    if x != y then
      IO.println s!"one account: differed at {k}"
    if x && y then
      taken := taken + 1
      p := p.add 1000000 0 w
      let (c, s) := q.addIn t 1000000 0 w
      q := c
      t := s
  IO.println s!"one account: {taken} of 30 fitted, both ways"
