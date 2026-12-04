import Solana.Leader

/-! `Leader.Tracker.add` checks every limit before it changes the tracker, and then changes its arrays in
place. It must answer exactly as adding the accounts one by one did (the version kept below as `before`):
the same tracker after, the same limit gone over, in the same words, for every transaction of a block,
accounts written twice in one transaction included. -/

/-- `Tracker.add` as it was, each account added in turn and the tracker as it was returned on a limit. -/
def before (t0 : Leader.Tracker) (l : Leader.Limits) (cost allocated : UInt64) (writable : Array ByteArray) : Leader.Tracker × String := Id.run do
  if t0.total + cost > l.block then
    return (t0, s!"its cost, {cost}, takes the block's to {t0.total + cost}, over {l.block} (WouldExceedMaxBlockCostLimit)")
  if cost > l.account then
    return (t0, s!"its cost, {cost}, is over the {l.account} an account may take (WouldExceedMaxAccountCostLimit)")
  if t0.allocated + allocated > l.allocated then
    return (t0, s!"it takes the bytes of accounts created to {t0.allocated + allocated}, over {l.allocated} (WouldExceedAccountDataBlockLimit)")
  let mut t := { t0 with total := t0.total + cost, allocated := t0.allocated + allocated }
  for key in writable do
    let at_ := Sbpf.keyAt t.slots t.accounts key
    if h : at_ < t.units.size then
      let now := t.units[at_] + cost
      if now > l.account then
        return (t0, s!"it takes the cost on account {Base58.encode key} to {now}, over {l.account} (WouldExceedMaxAccountCostLimit)")
      t := { t with units := t.units.set at_ now h }
    else
      t := { t with slots := Leader.keyLinkGrowing t.slots t.accounts key, accounts := t.accounts.push key, units := t.units.push cost }
  return (t, "")

/-- What a tracker holds, to compare two: the totals, then each account written with its cost. -/
def shown (t : Leader.Tracker) : String := Id.run do
  let mut s := s!"{t.total} {t.allocated} {t.accounts.size}"
  for h : i in [0:t.accounts.size] do
    let a := t.accounts[i]
    let units := if hu : i < t.units.size then t.units[i] else 0
    s := s ++ s!" {Wire.u64 a 0}:{units}"
  return s

/-- A 32-byte address whose first byte is `n` (below 256). -/
def keyOf (n : UInt64) : ByteArray :=
  Wire.putU64 (Wire.putU64 (Wire.putU64 (Wire.putU64 (ByteArray.emptyWithCapacity 32) n) n) (n * 0x9E3779B97F4A7C15)) 0x1716151413121110

/-- Whether `s` has `part` in it. -/
def says (s part : String) : Bool := Id.run do
  let b := s.toUTF8
  let p := part.toUTF8
  for i in [0:b.size + 1 - p.size] do
    let mut same := true
    for j in [0:p.size] do
      if b.get! (i + j) != p.get! j then
        same := false
    if same then
      return true
  return false

def next (x : UInt64) : UInt64 := x * 6364136223846793005 + 1442695040888963407

def main : IO Unit := do
  let mut r : UInt64 := 7
  let mut blocks := 0
  let mut txs := 0
  let mut refused := 0
  -- how many were refused by each limit: the block's cost, one account's (the cost alone, or on an account
  -- written), the bytes created
  let mut byKind : Array Nat := #[0, 0, 0, 0]
  let mut differ := 0
  for _ in [0:200] do
    -- limits small enough that each of them is gone over now and then, other ones for each block
    r := next r
    let blockLimit := (r >>> 33) % 130000 + 20000
    r := next r
    let l : Leader.Limits := ⟨blockLimit, 9000, (r >>> 33) % 55000 + 5000⟩
    let mut a := Leader.Tracker.empty
    let mut b := Leader.Tracker.empty
    blocks := blocks + 1
    for _ in [0:60] do
      r := next r
      let cost := (r >>> 33) % 9600 + 1
      r := next r
      let allocated := (r >>> 33) % 2000
      r := next r
      let n := ((r >>> 33) % 6).toNat
      let mut writable : Array ByteArray := Array.emptyWithCapacity 8
      for _ in [0:n] do
        r := next r
        -- 40 accounts in all, so that they are written again, and now and then twice in one transaction
        writable := writable.push (keyOf ((r >>> 33) % 40))
      let (a2, whyA) := a.add l cost allocated writable
      let (b2, whyB) := before b l cost allocated writable
      txs := txs + 1
      if whyA != "" then
        refused := refused + 1
        let kind := if says whyA "takes the block's" then 0
          else if says whyA "on account" then 2
          else if says whyA "an account may take" then 1 else 3
        if hk : kind < byKind.size then
          byKind := byKind.set kind (byKind[kind] + 1) hk
      if whyA != whyB || shown a2 != shown b2 then
        differ := differ + 1
        if differ <= 3 then
          IO.println s!"DIFFERS: {whyA} / {whyB}; {shown a2} / {shown b2}"
      a := a2
      b := b2
  IO.println s!"{blocks} blocks, {txs} transactions, {refused} over a limit: {byKind[0]!} the block's cost, {byKind[1]!} an account's cost alone, {byKind[2]!} the cost on an account written, {byKind[3]!} the bytes created"
  IO.println s!"differing from adding one by one: {differ}"
