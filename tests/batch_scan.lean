import Solana.Block

/-! Checking a block's entries as its shreds arrive (`Block.readyFrom`, then `Block.entriesFrom`): how
far the shreds that have arrived can be checked, found by looking at each shred once.

The follow tile used to look again, at every shred that arrived, at all of a slot's shreds since the
last batch it had checked. A leader that never marks the end of a batch made that every shred of the
slot, at every shred: up to 32,768 x 32,768 / 2 looks for one slot. Here the shreds of a block arrive
out of order, one at a time, and after each the batches the scan finds must be those a full rescan
finds, and checking a stretch at a time must come to what checking the whole block at once does. -/

def ticks (n : Nat) : Array (Array ByteArray) := Array.replicate n (Array.emptyWithCapacity 0)

/-- The data shreds of a block made of `pieces` (the last entry's hash `last`), signed by a made-up leader. -/
def dataShreds (pieces : Array ByteArray × ByteArray) : Array ByteArray := Id.run do
  let seed := Sha256.hash "a leader".toUTF8
  let (shreds, _) := Block.make seed (Ed25519.publicKey seed) 1000 999 1 (Sha256.hash "a chained root".toUTF8)
    pieces.2 pieces.1
  let mut data : Array ByteArray := Array.emptyWithCapacity shreds.size
  for p in shreds do
    if (Shred.parse p).isData then
      data := data.push p
  return data

/-- Batches of so many ticks each, chained, and the last entry's hash. -/
def tickBatches (counts : Array Nat) : Array ByteArray × ByteArray := Id.run do
  let mut hash := Sha256.hash "the parent's blockhash".toUTF8
  let mut out : Array ByteArray := Array.emptyWithCapacity counts.size
  for n in counts do
    let (batch, next) := Block.entries hash (ticks n)
    out := out.push batch
    hash := next
  return (out, hash)

/-- As the follow tile did before: from `done` up to the first shred missing, every shred looked at.
The end of the last batch among them, and how many were looked at. -/
def rescan (shreds : Array ByteArray) (done : Nat) : Nat × Nat := Id.run do
  let mut upTo := done
  let mut looked := 0
  let mut going := true
  for hi : i in [done:shreds.size] do
    if going then
      let p := shreds[i]'hi.upper
      if p.size == 0 then
        going := false
      else
        looked := looked + 1
        if (Shred.parse p).flags &&& Shred.flagDataComplete != 0 then
          upTo := i + 1
  return (upTo, looked)

def inOrder (n : Nat) : Array Nat := Id.run do
  let mut out : Array Nat := Array.emptyWithCapacity n
  for i in [0:n] do
    out := out.push i
  return out

/-- The order the shreds of a block of `n` arrive in: windows of 7, each back to front. -/
def arrival (n : Nat) : Array Nat := Id.run do
  let mut out : Array Nat := Array.emptyWithCapacity n
  let mut base := 0
  while base < n do
    let top := min (base + 7) n
    let mut k := top
    while k > base do
      k := k - 1
      out := out.push k
    base := top
  return out

/-- The shreds arriving one at a time in `order`, each followed by what the follow tile does: find how far
they can be checked, and check that far. Reports whether every step found what a full rescan finds, how
many shreds were looked at in all, and by a full rescan at each step, and whether the end result is what
checking the whole block at once gives. -/
def follow (label : String) (data : Array ByteArray) (order : Array Nat) : IO Unit := do
  let first := if h : 0 < data.size then Shred.parse (data[0]'h) else Shred.parse ByteArray.empty
  let mut held : Array ByteArray := Array.replicate data.size ByteArray.empty
  let mut pre := Block.Progress.none
  let mut scan := 0
  let mut looked := 0
  let mut lookedBefore := 0
  let mut same := true
  let mut steps := 0
  for k in order do
    if hk : k < data.size then
      held := held.set! k (data[k]'hk)
    let (next, upTo) := Block.readyFrom held pre.shreds scan
    looked := looked + (next - max pre.shreds scan)
    let (expected, before) := rescan held pre.shreds
    lookedBefore := lookedBefore + before
    if upTo != expected then
      same := false
    scan := next
    if upTo != pre.shreds then
      pre := Block.entriesFrom held upTo pre first
      steps := steps + 1
  let whole := Block.entriesFrom data data.size Block.Progress.none first
  let agrees := pre.error == whole.error && pre.shreds == whole.shreds && pre.hash == whole.hash &&
    pre.entries == whole.entries && pre.ticks == whole.ticks && pre.bytes == whole.bytes
  IO.println s!"{label}: {data.size} shreds, checked in {steps} stretches, as a full rescan finds them: {same}"
  IO.println s!"  shreds looked at: {looked}, by a full rescan at each shred: {lookedBefore}"
  IO.println s!"  {pre.entries} entries, {pre.ticks} ticks, the same as the whole block checked at once: {agrees}{if pre.error == "" then "" else s!" ({pre.error})"}"

def main : IO Unit := do
  -- batches of different lengths, the shreds arriving out of order
  let mixed := dataShreds (tickBatches #[1, 300, 20, 2000, 50, 700])
  follow "batches of 1 to 2000 ticks, out of order" mixed (arrival mixed.size)
  -- a leader that never marks the end of a batch: one batch for the whole block, in order
  let one := dataShreds (tickBatches #[20000])
  follow "one batch the length of the block, in order" one (inOrder one.size)
  follow "the same, out of order" one (arrival one.size)
  -- nothing past a shred missing is looked at until it arrives
  let mut held : Array ByteArray := Array.replicate mixed.size ByteArray.empty
  held := held.set! 0 mixed[0]!
  held := held.set! 2 mixed[2]!
  let (next, upTo) := Block.readyFrom held 0 0
  IO.println s!"shreds 0 and 2 here: scan stops at {next}, batches end at {upTo}"
