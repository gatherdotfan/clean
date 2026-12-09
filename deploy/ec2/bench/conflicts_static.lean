import RunReplay

/-! What the block before stands in the way of, from saved blocks alone, without the state they ran on (R4,
cross-slot speculation; `RunReplay.Conflicts`, which `leansol replay --conflicts` counts as it executes).

    conflicts_static BLOCKS FROM TO [hot | reach]

BLOCKS is a directory of saved blocks (`leansol replay --blocks`); every block from slot FROM to TO there whose
parent is there too is counted against it, with `RunReplay.Conflicts.of`, and said in a `conflicts` line as
replay says it, then summed up. What a block "changed" is taken here as
what it may write, as the runtime locks it: every address its transactions name writable, whether they
failed or not, and the clock and recent slot hashes. A transaction that calls the vote program has the
accounts it may write (its fee payer aside) taken as vote accounts; a sysvar is an address whose name starts
"Sysvar" (`isSysvar`).

What it does not see, so that the share in the way it gives is a lower bound of the share a runtime's locks
would hold back: the addresses transactions take from address tables (only the tables themselves count, as
read), and what a block changes outside its transactions (the footer's vote accounts, the fee collector,
stake rewards). -/

open RunReplay

/-- The uses of `tx` as far as its message alone tells them (`RunReplay.usesOf`, without what its address
tables hold: each table is used, read only). -/
def staticUses (tx : Tx.Transaction) : Array (ByteArray × Bool) := Id.run do
  let msg := tx.message
  let keys := msg.keys
  let mut writable : Array Bool := Array.emptyWithCapacity keys.size
  for i in [0:keys.size] do
    writable := writable.push (if i < msg.signers then i < msg.signers - msg.readonlySigned else i < keys.size - msg.readonlyUnsigned)
  let mut uses : Array (ByteArray × Bool) := Array.emptyWithCapacity (keys.size + 4)
  for l in msg.lookups do
    uses := uses.push (l.table, false)
  let mut loaderPresent := false
  for key in keys do
    if key == Sbpf.loaderId then
      loaderPresent := true
  for ix in msg.instructions do
    if h : !loaderPresent ∧ ix.program < writable.size then
      writable := writable.set ix.program false h.2
  for hk : k in [0:keys.size] do
    uses := uses.push (keys[k], Bank.writableAt writable k && !(Bank.reserved keys[k]))
  return uses

/-- Whether `tx` calls the vote program. -/
def votes (tx : Tx.Transaction) : Bool := Id.run do
  for ix in tx.message.instructions do
    if h : ix.program < tx.message.keys.size then
      if tx.message.keys[ix.program] == Sbpf.voteProgram then
        return true
  return false

/-- Whether `key` is a sysvar's: their names all start "Sysvar", and so their bytes 06 a7 d5 17. -/
def isSysvar (key : ByteArray) : Bool :=
  key.size == 32 && Wire.u8 key 0 == 0x06 && Wire.u8 key 1 == 0xa7 && Wire.u8 key 2 == 0xd5 && Wire.u8 key 3 == 0x17

/-- What `txs` may write, as accounts whose owner says what they are (`Conflicts.of` asks only that): a vote
account, a sysvar or another; with the clock and the recent slot hashes. -/
def mayWrite (txs : Array Tx.Transaction) : Array UInt64 × Array Sbpf.Account := Id.run do
  let mut slots : Array UInt64 := Array.replicate 1024 0
  let mut accounts : Array Sbpf.Account := Array.emptyWithCapacity 4096
  for key in #[Sbpf.clockSysvar, Sbpf.slotHashesSysvar] do
    slots := Sbpf.accountLinkGrowing slots accounts key
    accounts := accounts.push ⟨key, Sbpf.sysvarOwner, 0, ByteArray.empty, false⟩
  for tx in txs do
    let voting := votes tx
    let payer := if h : 0 < tx.message.keys.size then tx.message.keys[0]'h else ByteArray.empty
    for kw in staticUses tx do
      let key := kw.1
      if kw.2 && Sbpf.accountAt slots accounts key == Sbpf.notFound then
        let owner := if isSysvar key then Sbpf.sysvarOwner else if voting && key != payer then Sbpf.voteProgram else ByteArray.empty
        slots := Sbpf.accountLinkGrowing slots accounts key
        accounts := accounts.push ⟨key, owner, 0, ByteArray.empty, false⟩
  return (slots, accounts)

/-- The `q`th percentile of what `counts` counts (how many of each value: of 0 to 1000, tenths of a percent). -/
def percentile (counts : Array UInt64) (q : UInt64) : String := Id.run do
  let mut all : UInt64 := 0
  for n in counts do
    all := all + n
  let mut seen : UInt64 := 0
  for hk : k in [0:counts.size] do
    seen := seen + counts[k]'hk.upper
    if 100 * seen >= q * all && all != 0 then
      return s!"{k / 10}.{k % 10}%"
  return "-"

def pct (a b : UInt64) : String :=
  if b == 0 then "-" else
    let t := (1000 * a + b / 2) / b
    s!"{t / 10}.{t % 10}%"

/-- `mayWrite`, less the addresses of `skip` (linked in `skipSlots`: `Sbpf.keyAt`). -/
def mayWriteBut (txs : Array Tx.Transaction) (skipSlots : Array UInt64) (skip : Array ByteArray) : Array UInt64 × Array Sbpf.Account := Id.run do
  let (_, all) := mayWrite txs
  let mut slots : Array UInt64 := Array.replicate 1024 0
  let mut accounts : Array Sbpf.Account := Array.emptyWithCapacity all.size
  for a in all do
    if Sbpf.keyAt skipSlots skip a.key == Sbpf.notFound then
      slots := Sbpf.accountLinkGrowing slots accounts a.key
      accounts := accounts.push a
  return (slots, accounts)

/-- The program `tx` calls first, the compute budget program aside. -/
def mainProgram (tx : Tx.Transaction) : ByteArray := Id.run do
  let budget := Base58.decode "ComputeBudget111111111111111111111111111111"
  for ix in tx.message.instructions do
    if h : ix.program < tx.message.keys.size then
      if tx.message.keys[ix.program] != budget then
        return tx.message.keys[ix.program]
  return ByteArray.empty

/-- `conflicts_static BLOCKS FROM TO hot`: the addresses the block before may write that hold back the most
transactions of the block after (counted once for each transaction that uses one), the 20 first with the
program the transactions using them call most; and the share free with the first 1, 5, 20 and 100 of them
not counted as in the way (as if what they hold could be passed on to the block after without it waiting). -/
def hot (dir : String) (first last : UInt64) : IO Unit := do
  let size : Nat := 8388608
  let mut slots : Array UInt64 := Array.replicate size 0
  let mut keys : Array ByteArray := Array.emptyWithCapacity 1048576
  let mut counts : Array UInt64 := Array.emptyWithCapacity 1048576
  let mut txs : UInt64 := 0
  let mut prevSlot : UInt64 := 0
  let mut prev : Array UInt64 × Array Sbpf.Account := (Array.emptyWithCapacity 0, Array.emptyWithCapacity 0)
  let mut slot := first
  while slot <= last do
    let w ← savedBlock dir slot
    if w.block.error == "" then
      let b := w.block.transactions
      if prevSlot != 0 && w.parent == prevSlot then
        txs := txs + b.size.toUInt64
        for tx in b do
          for kw in staticUses tx do
            if Sbpf.accountAt prev.1 prev.2 kw.1 != Sbpf.notFound then
              let at_ := Sbpf.keyAt slots keys kw.1
              if at_ == Sbpf.notFound then
                if 2 * keys.size < size then
                  slots := Sbpf.keyLink slots keys kw.1 keys.size
                  keys := keys.push kw.1
                  counts := counts.push 1
              else if h : at_ < counts.size then
                counts := counts.set at_ (counts[at_] + 1)
      prevSlot := slot
      prev := mayWrite b
    slot := slot + 1
  -- (the 100 counted most, the most first)
  let mut top : Array ByteArray := Array.emptyWithCapacity 100
  let mut topCounts : Array UInt64 := Array.emptyWithCapacity 100
  let mut left := counts
  for _ in [0:100] do
    let mut best : Nat := Sbpf.notFound
    let mut most : UInt64 := 0
    for hk : k in [0:left.size] do
      if left[k]'hk.upper > most then
        most := left[k]'hk.upper
        best := k
    if h : best < left.size ∧ best < keys.size then
      top := top.push (keys[best]'h.2)
      topCounts := topCounts.push most
      left := left.set best 0 h.1
  IO.println s!"hot: {keys.size} addresses held back a transaction, of {txs} transactions"
  -- (second pass: the share free without the first 1, 5, 20, 100; and the programs calling the first 20)
  let cuts : Array Nat := #[1, 5, 20, 100]
  let mut free : Array UInt64 := #[0, 0, 0, 0]
  let mut cutSlots : Array (Array UInt64) := Array.emptyWithCapacity 4
  let mut cutKeys : Array (Array ByteArray) := Array.emptyWithCapacity 4
  for n in cuts do
    let mut t : Array UInt64 := Array.replicate 512 0
    let mut ks : Array ByteArray := Array.emptyWithCapacity n
    for hk : k in [0:min n top.size] do
      t := Sbpf.keyLink t ks (top[k]'hk.upper) ks.size
      ks := ks.push (top[k]'hk.upper)
    cutSlots := cutSlots.push t
    cutKeys := cutKeys.push ks
  let mut programs : Array (Array (ByteArray × UInt64)) := Array.replicate 20 (Array.emptyWithCapacity 8)
  let top20Slots := cutSlots[2]!
  let top20 := cutKeys[2]!
  prevSlot := 0
  let mut prevTxs : Array Tx.Transaction := Array.emptyWithCapacity 0
  slot := first
  while slot <= last do
    let w ← savedBlock dir slot
    if w.block.error == "" then
      let b := w.block.transactions
      if prevSlot != 0 && w.parent == prevSlot then
        let mut uses : Array (Array (ByteArray × Bool)) := Array.emptyWithCapacity b.size
        for tx in b do
          uses := uses.push (staticUses tx)
        for hc : c in [0:cuts.size] do
          let skip := if hs : c < cutKeys.size then cutKeys[c]'hs else Array.emptyWithCapacity 0
          let m := mayWriteBut prevTxs (if hs : c < cutSlots.size then cutSlots[c]'hs else Array.emptyWithCapacity 0) skip
          let r := Conflicts.of m.1 m.2 b uses
          if hf : c < free.size then
            free := free.set c (free[c]'hf + b.size.toUInt64 - r.direct - r.behind)
        let (_, prevAll) := mayWrite prevTxs
        let prevSlots := (mayWrite prevTxs).1
        for ht : t in [0:min b.size uses.size] do
          have : t < min b.size uses.size := ht.upper
          let p := mainProgram (b[t]'(by omega))
          for kw in uses[t]'(by omega) do
            let k := Sbpf.keyAt top20Slots top20 kw.1
            if k != Sbpf.notFound && Sbpf.accountAt prevSlots prevAll kw.1 != Sbpf.notFound then
              if hk : k < programs.size then
                let mut tally := programs[k]'hk
                let mut found := false
                for hj : j in [0:tally.size] do
                  if (tally[j]'hj.upper).1 == p then
                    tally := tally.set j (p, (tally[j]'hj.upper).2 + 1) (by simp; exact hj.upper)
                    found := true
                if !found then
                  tally := tally.push (p, 1)
                programs := programs.set k tally hk
      prevSlot := slot
      prevTxs := b
    slot := slot + 1
  for hk : k in [0:min 20 top.size] do
    let tally := if hp : k < programs.size then programs[k]'hp else Array.emptyWithCapacity 0
    let mut best : ByteArray := ByteArray.empty
    let mut most : UInt64 := 0
    let mut all : UInt64 := 0
    for e in tally do
      all := all + e.2
      if e.2 > most then
        most := e.2
        best := e.1
    let n := if hc : k < topCounts.size then topCounts[k]'hc else 0
    IO.println s!"hot {k + 1}: {Base58.encode (top[k]'(Nat.lt_of_lt_of_le hk.upper (Nat.min_le_right _ _)))} held back {n} transactions ({pct n txs}); called most by them: {Base58.encode best} ({pct most all})"
  for hc : c in [0:min cuts.size free.size] do
    have : c < min cuts.size free.size := hc.upper
    IO.println s!"hot: without the first {cuts[c]'(by omega)} not counted as in the way: {free[c]'(by omega)} of {txs} free ({pct (free[c]'(by omega)) txs})"

/-- For `reach`: an address's place in `keys` (linked in `slots`), entered if it is not there yet, with room
kept (`marks` grows with it: one word each, 0 for none). -/
def placeOf (slots : Array UInt64) (keys : Array ByteArray) (marks : Array UInt64) (key : ByteArray)
    : Array UInt64 × Array ByteArray × Array UInt64 × Nat :=
  let at_ := Sbpf.keyAt slots keys key
  if at_ != Sbpf.notFound then (slots, keys, marks, at_)
  else (Sbpf.keyLink slots keys key keys.size, keys.push key, marks.push 0, keys.size)

def setAt (a : Array UInt64) (k : Nat) (v : UInt64) : Array UInt64 := if h : k < a.size then a.set k v h else a

def markOf (marks : Array UInt64) (k : Nat) : UInt64 := if h : k < marks.size then marks[k]'h else 0

/-- `conflicts_static BLOCKS FROM TO reach`: how far into the block before (in the order of its transactions)
each transaction of the block after must wait, by the runtime's locks: for the last transaction there that
writes an address it uses, or that uses one it writes; or for one before it in its own block that waits so (as
far as that one does). The clock counts as written at the block before's start (it follows from the slot), the
recent slot hashes at its end (from its bank hash). Said as the share of the block after's transactions that
could start once the first 0%, 10%, 25%, 50%, 75%, 90% of the block before's had run, and those that wait for its
last. In tenths of a percent of the block before's transactions, each transaction's place counted at its end. -/
def reach (dir : String) (first last : UInt64) : IO Unit := do
  let marksAt : Array UInt64 := #[0, 100, 250, 500, 750, 900, 999, 1000]
  let mut counts : Array UInt64 := Array.replicate marksAt.size 0
  let mut txs : UInt64 := 0
  let mut prevSlot : UInt64 := 0
  let mut prevTxs : Array Tx.Transaction := Array.emptyWithCapacity 0
  let mut slot := first
  while slot <= last do
    let w ← savedBlock dir slot
    if w.block.error == "" then
      let b := w.block.transactions
      if prevSlot != 0 && w.parent == prevSlot && prevTxs.size != 0 then
        let n := prevTxs.size.toUInt64
        -- (the block before: for each address, 1000 * (place + 1) / n of the last to write it, and of the last to use it)
        let mut slots : Array UInt64 := Array.replicate 65536 0
        let mut keys : Array ByteArray := Array.emptyWithCapacity 16384
        let mut lastW : Array UInt64 := Array.emptyWithCapacity 16384
        let mut lastU : Array UInt64 := Array.emptyWithCapacity 16384
        let mut i : UInt64 := 0
        for tx in prevTxs do
          i := i + 1
          let at_ := 1000 * i / n
          for kw in staticUses tx do
            if 2 * keys.size + 2 < slots.size then
              let (s1, k1, w1, p) := placeOf slots keys lastW kw.1
              slots := s1
              keys := k1
              lastW := w1
              if lastU.size < keys.size then
                lastU := lastU.push 0
              if kw.2 then
                lastW := setAt lastW p at_
              lastU := setAt lastU p at_
        -- (the clock: at the start; the recent slot hashes: at the end)
        let (s2, k2, w2, pc) := placeOf slots keys lastW Sbpf.clockSysvar
        slots := s2
        keys := k2
        lastW := setAt w2 pc 0
        if lastU.size < keys.size then
          lastU := lastU.push 0
        let (s3, k3, w3, ph) := placeOf slots keys lastW Sbpf.slotHashesSysvar
        slots := s3
        keys := k3
        lastW := setAt w3 ph 1000
        if lastU.size < keys.size then
          lastU := lastU.push 0
        -- (the block after, in order: what each of its addresses waits for, so far, as written and as used)
        let mut aSlots : Array UInt64 := Array.replicate 65536 0
        let mut aKeys : Array ByteArray := Array.emptyWithCapacity 16384
        let mut aW : Array UInt64 := Array.emptyWithCapacity 16384
        let mut aU : Array UInt64 := Array.emptyWithCapacity 16384
        for tx in b do
          let uses := staticUses tx
          let mut r : UInt64 := 0
          for kw in uses do
            let p := Sbpf.keyAt slots keys kw.1
            if p != Sbpf.notFound then
              r := max r (if kw.2 then markOf lastU p else markOf lastW p)
            let q := Sbpf.keyAt aSlots aKeys kw.1
            if q != Sbpf.notFound then
              r := max r (if kw.2 then markOf aU q else markOf aW q)
          for kw in uses do
            if 2 * aKeys.size + 2 < aSlots.size then
              let (s4, k4, w4, q) := placeOf aSlots aKeys aW kw.1
              aSlots := s4
              aKeys := k4
              aW := w4
              if aU.size < aKeys.size then
                aU := aU.push 0
              if kw.2 then
                aW := setAt aW q (max (markOf aW q) r)
              aU := setAt aU q (max (markOf aU q) r)
          txs := txs + 1
          for hm : m in [0:marksAt.size] do
            if r <= marksAt[m]'hm.upper then
              counts := setAt counts m (markOf counts m + 1)
      prevSlot := slot
      prevTxs := b
    slot := slot + 1
  IO.println s!"reach: {txs} transactions of blocks after their parent; free to start once the parent's first ..."
  for hm : m in [0:min marksAt.size counts.size] do
    have : m < min marksAt.size counts.size := hm.upper
    let at_ := marksAt[m]'(by omega)
    IO.println s!"reach: {at_ / 10}.{at_ % 10}% had run: {counts[m]'(by omega)} ({pct (counts[m]'(by omega)) txs})"

def main : IO Unit := do
  let args ← RunProgram.args
  if args.size == 5 && RunProgram.part args 4 == "reach" then
    reach (RunProgram.part args 1) (RunBlock.number (RunProgram.part args 2)) (RunBlock.number (RunProgram.part args 3))
    return
  if args.size == 5 && RunProgram.part args 4 == "hot" then
    hot (RunProgram.part args 1) (RunBlock.number (RunProgram.part args 2)) (RunBlock.number (RunProgram.part args 3))
    return
  if args.size != 4 then
    IO.println "usage: conflicts_static BLOCKS FROM TO"
    return
  let dir := RunProgram.part args 1
  let first := RunBlock.number (RunProgram.part args 2)
  let last := RunBlock.number (RunProgram.part args 3)
  let mut prevSlot : UInt64 := 0
  let mut prev : Array UInt64 × Array Sbpf.Account := (Array.emptyWithCapacity 0, Array.emptyWithCapacity 0)
  let mut blocks : UInt64 := 0
  let mut skipped : UInt64 := 0
  let mut txs : UInt64 := 0
  let mut voteTxs : UInt64 := 0
  let mut direct : UInt64 := 0
  let mut kinds : Array UInt64 := #[0, 0, 0, 0]
  let mut readOnly : UInt64 := 0
  let mut behind : UInt64 := 0
  let mut withTables : UInt64 := 0
  -- (of the transactions that do not vote: how many, and how many free)
  let mut others : UInt64 := 0
  let mut othersFree : UInt64 := 0
  -- (each block's share free, in tenths of a percent)
  let mut shares : Array UInt64 := Array.replicate 1001 0
  let mut slot := first
  while slot <= last do
    let w ← savedBlock dir slot
    if w.block.error == "" then
      let b := w.block.transactions
      if prevSlot != 0 && w.parent == prevSlot then
        let mut uses : Array (Array (ByteArray × Bool)) := Array.emptyWithCapacity b.size
        for tx in b do
          uses := uses.push (staticUses tx)
          if tx.message.lookups.size != 0 then
            withTables := withTables + 1
        let c := Conflicts.of prev.1 prev.2 b uses
        IO.println (Conflicts.line slot w.parent b.size c false)
        blocks := blocks + 1
        txs := txs + b.size.toUInt64
        direct := direct + c.direct
        kinds := #[kinds[0]! + c.votes, kinds[1]! + c.others, kinds[2]! + c.payers, kinds[3]! + c.sysvars]
        readOnly := readOnly + c.readOnly
        behind := behind + c.behind
        let free := b.size.toUInt64 - c.direct - c.behind
        let share := (if b.size == 0 then 1000 else 1000 * free / b.size.toUInt64).toNat
        if h : share < shares.size then
          shares := shares.set share (shares[share] + 1)
        for ht : t in [0:min b.size c.free.size] do
          have : t < min b.size c.free.size := ht.upper
          if votes (b[t]'(by omega)) then
            voteTxs := voteTxs + 1
          else
            others := others + 1
            if c.free[t]'(by omega) == 1 then
              othersFree := othersFree + 1
      else if prevSlot != 0 then
        skipped := skipped + 1
      prevSlot := slot
      prev := mayWrite b
    slot := slot + 1
  let free := txs - direct - behind
  IO.println s!"summary: {blocks} blocks counted against their parent ({skipped} whose parent was not the block before, not counted); {txs} transactions, {voteTxs} of them votes, {withTables} with address tables"
  IO.println s!"summary: in the way {direct} ({pct direct txs}): a vote account {kinds[0]!} ({pct kinds[0]! txs}), another account {kinds[1]!} ({pct kinds[1]! txs}), only the fee payer {kinds[2]!} ({pct kinds[2]! txs}), only sysvars {kinds[3]!} ({pct kinds[3]! txs}); only reading {readOnly}"
  IO.println s!"summary: waiting on those in the block {behind} ({pct behind txs}); free {free} ({pct free txs}); of those not voting {othersFree} of {others} free ({pct othersFree others})"
  IO.println s!"summary: the share free per block, p10 {percentile shares 10}, p50 {percentile shares 50}, p90 {percentile shares 90}"
