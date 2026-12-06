import RunReplay

/-! What `RunReplay.step` takes from what was worked out ahead for a block (`Ahead`) while its parent ran.

The status-cache check: for blocks of transactions with no repeat, a repeat within the block, one in an older
block of the status cache, one in the newest (which was not there yet while the parent ran), and a first word
seen before with another second word, worked out ahead any number of steps (`Ahead.work`, none to all),
`repeatedAhead` must say what `Leader.repeated` says, word for word.

The plan: kept (`Ahead.check`) if the parent changed none of the address tables it read, dropped if it changed
one. -/

open RunReplay

def next (x : UInt64) : UInt64 :=
  let a := x ^^^ (x <<< 13)
  let b := a ^^^ (a >>> 7)
  b ^^^ (b <<< 17)

def main : IO Unit := do
  let world : World := ⟨Array.emptyWithCapacity 0, Array.emptyWithCapacity 0, Held.empty 1024,
    Array.emptyWithCapacity 0, Held.empty 1024, ByteArray.empty, AccountCache.off, Held.empty 1⟩
  let mut rng : UInt64 := 0x9E3779B97F4A7C15
  let mut agree := 0
  let mut cases := 0
  let mut found := 0
  for kind in [0:5] do
    for round in [0:60] do
      -- (a status cache of 1 to 20 blocks of up to 30 transactions; the block's own 40)
      rng := next rng
      let blocks := (rng % 20).toNat + 1
      let mut cache : Array (Array UInt64) := Array.emptyWithCapacity blocks
      for _ in [0:blocks] do
        rng := next rng
        let count := (rng % 31).toNat
        let mut block : Array UInt64 := Array.emptyWithCapacity (2 * count)
        for _ in [0:count] do
          rng := next rng
          block := block.push (rng ||| 1)
          rng := next rng
          block := block.push rng
        cache := cache.push block
      let mut pairs : Array (UInt64 × UInt64) := Array.emptyWithCapacity 40
      for _ in [0:40] do
        rng := next rng
        let a := rng ||| 1
        rng := next rng
        pairs := pairs.push (a, rng)
      -- (1: a repeat within the block; 2: one in an older block; 3: one in the newest; 4: a first word met
      -- before, with another second word)
      rng := next rng
      let t := (rng % 40).toNat
      let u := ((rng >>> 8) % 40).toNat
      let b := ((rng >>> 16) % blocks.toUInt64).toNat
      let (a, w) := if h : t < pairs.size then pairs[t] else (0, 0)
      let copied := if h : u < pairs.size then pairs[u] else (0, 0)
      if kind == 1 && t != u then
        if h : t < pairs.size then
          pairs := pairs.set t copied h
      if kind == 2 || kind == 3 || kind == 4 then
        let at_ := if kind == 3 then blocks - 1 else b
        if h : at_ < cache.size then
          let grown := (cache[at_].push a).push (if kind == 4 then w + 1 else w)
          cache := cache.set at_ grown h
      -- (worked out ahead: the cache less its newest block, as the parent's status cache kept it)
      let mut older : Array (Array UInt64) := Array.emptyWithCapacity blocks
      for k in [0:cache.size - 1] do
        if h : k < cache.size then
          older := older.push cache[k]
      let mut ahead : Ahead := { Ahead.none with
        slot := 7, pairs := pairs, older := older }
      rng := next rng
      let steps := (rng % (blocks.toUInt64 + 4)).toNat
      for _ in [0:steps] do
        ahead ← ahead.work world StatusCache.empty
      let want := Leader.repeated cache pairs
      let got := repeatedAhead cache pairs ahead
      cases := cases + 1
      if want != "" then
        found := found + 1
      if got == want then
        agree := agree + 1
      else
        IO.println s!"kind {kind} round {round} after {steps} steps: {got} / {want}"
      -- (and with nothing worked out ahead)
      if repeatedAhead cache pairs Ahead.none != want then
        IO.println s!"kind {kind} round {round} with nothing ahead differs"
  IO.println s!"status cache: {agree} of {cases} agree ({found} found a repeat)"
  -- the plan, against the accounts the parent changed
  let table := Sha256.hash "a table".toUTF8
  let other := Sha256.hash "another account".toUTF8
  let withPlan : Ahead := { Ahead.none with
    slot := 7, tables := #[table], done := true, planned := #[#[table]] }
  let mut touched : Array Sbpf.Account := Array.emptyWithCapacity 4
  let mut touchedSlots : Array UInt64 := Array.replicate 64 0
  touchedSlots := Sbpf.accountLinkGrowing touchedSlots touched other
  touched := touched.push (absent other)
  let kept := withPlan.check touchedSlots touched
  IO.println s!"plan, its table unchanged: {if kept.done && kept.planned.size == 1 then "kept" else "dropped"}"
  touchedSlots := Sbpf.accountLinkGrowing touchedSlots touched table
  touched := touched.push (absent table)
  let dropped := withPlan.check touchedSlots touched
  IO.println s!"plan, its table changed: {if dropped.done || dropped.planned.size != 0 || dropped.started then "kept" else "dropped"}"
