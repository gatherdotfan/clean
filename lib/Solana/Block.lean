import Solana.Shred
import Solana.Entry

/-!
# Checking a block

Given the data shreds of one slot, this checks everything that can be
checked about the block without executing it:

1. every shred is on a Merkle path to a root, and shreds of the same set
   agree on the root;
2. each root is signed by the same key, the slot's leader;
3. each set names the root of the set before it;
4. the shreds' data, joined in order, parses as entries and block markers
   (a header naming the parent block, a footer with the leader's bank hash);
5. the entries' hashes form an unbroken proof-of-history chain;
6. every signature of every transaction verifies.

Fast leader handover (Alpenglow, SIMD-0337; Agave's `alpenglow_fast_leader_handover`): the first block of
a leader's window may start on a parent the leader only expected, and then switch, with an `UpdateParent`
marker naming the parent the cluster made ready. The block is then what follows the marker, built on that
parent: what came before it (the prefix) stays in the shreds, and in the block's id, but none of it is
executed, checked or linked (Agave replays such a block from the marker's set of shreds on; a prefix that
fails is forgiven by the marker, `soft_dead_reason`). The marker must start a set of shreds (the one before
completing its data), only one may be in a block, only in the first slot of a window, and it must name an
earlier parent than the shreds do, or another block of the same slot (Agave's blockstore marks a block
dead otherwise, whatever the feature: `ParentInfo`). Whether the feature is on is not known here: a block
with the marker passes these checks either way, and the executor refuses it if the feature is off.
-/

namespace Block

structure Report where
  /-- empty if the block passed every check that was made -/
  error : String
  slot : UInt64
  parentSlot : UInt64
  leader : ByteArray
  shreds : Nat
  sets : Nat
  entries : Nat
  ticks : Nat
  transactions : Nat
  signatures : Nat
  /-- sha256 evaluations recomputed for the proof of history -/
  hashes : UInt64
  /-- whether the first entry could be checked against the block before -/
  linked : Bool
  /-- the hash of the last entry: the block's blockhash -/
  blockhash : ByteArray
  bytes : Nat
  /-- from the block's header marker: the Merkle root of the parent block's last set of shreds -/
  parentId : ByteArray
  /-- from the block's footer marker: the hash of all state after this block, as the leader computed it -/
  bankHash : ByteArray
  /-- from the footer: the software that produced the block -/
  producer : String
  /-- What ties the block to its parent, so that the tie can be checked later if the parent is not
  known yet: the root its first set of shreds names, and its first entry (hash count, what its
  transactions mix in, and the hash it claims). -/
  firstChained : ByteArray
  firstCount : UInt64
  firstMixin : ByteArray
  firstHash : ByteArray
  /-- fast leader handover: the index of the shred an `UpdateParent` marker starts at, 0 if the block has none.
  With one, `parentSlot` and `parentId` are the parent it names, the first entry is the first after it (the
  one that must follow that parent's blockhash), and `firstChained` is still the root the first set names,
  that of the parent the shreds name: it ties the block to no parent. -/
  update : Nat
  deriving Inhabited

def failed (why : String) : Report :=
  ⟨why, 0, 0, ByteArray.empty, 0, 0, 0, 0, 0, 0, 0, false, ByteArray.empty, 0, ByteArray.empty, ByteArray.empty, "", ByteArray.empty, 0, ByteArray.empty, ByteArray.empty, 0⟩

def printable (b : ByteArray) : String := Id.run do
  let mut out := ByteArray.emptyWithCapacity b.size
  for c in b do
    out := out.push (if c >= 32 && c < 127 then c else 63)
  return String.fromUTF8! out

/-- Which of `candidates` (32-byte keys, back to back) signed `root`? Returns its offset, or `Wire.bad`.
`hint` (an offset, or `Wire.bad`) is tried first. -/
def signer (candidates : ByteArray) (hint : Nat) (signature root : ByteArray) : Nat := Id.run do
  if hint < candidates.size && hint + 32 <= candidates.size && Ed25519.verify (candidates.extract hint (hint + 32)) signature root then
    return hint
  for i in [0:candidates.size / 32] do
    if 32 * i != hint && Ed25519.verify (candidates.extract (32 * i) (32 * i + 32)) signature root then
      return 32 * i
  return Wire.bad

/-- The entry batches of the shreds `[start, stop)`: their data joined up to each "data complete" mark. -/
def batchesIn (shreds : Array ByteArray) (start stop : Nat) : Array ByteArray := Id.run do
  let mut out : Array ByteArray := Array.emptyWithCapacity 64
  let mut current := ByteArray.emptyWithCapacity 65536
  for hi : i in [start:min stop shreds.size] do
    have : i < min stop shreds.size := hi.upper
    let p := shreds[i]'(by omega)
    let h := Shred.parse p
    current := current ++ Shred.data p h
    if h.flags &&& Shred.flagDataComplete != 0 then
      out := out.push current
      current := ByteArray.emptyWithCapacity 65536
  if current.size != 0 then
    out := out.push current
  return out

/-- The entry batches of a slot: the shreds' data joined up to each "data complete" mark. -/
def batches (shreds : Array ByteArray) : Array ByteArray := batchesIn shreds 0 shreds.size

/-- `batchesIn`, each batch with the index of the shred it starts at. -/
def batchesAt (shreds : Array ByteArray) (start stop : Nat) : Array (Nat × ByteArray) := Id.run do
  let mut out : Array (Nat × ByteArray) := Array.emptyWithCapacity 64
  let mut current := ByteArray.emptyWithCapacity 65536
  let mut from_ := start
  for hi : i in [start:min stop shreds.size] do
    have : i < min stop shreds.size := hi.upper
    let p := shreds[i]'(by omega)
    let h := Shred.parse p
    current := current ++ Shred.data p h
    if h.flags &&& Shred.flagDataComplete != 0 then
      out := out.push (from_, current)
      current := ByteArray.emptyWithCapacity 65536
      from_ := i + 1
  if current.size != 0 then
    out := out.push (from_, current)
  return out

/-- Why an `UpdateParent` marker (`batch`, its contents `length` bytes long) starting at shred `at_` makes
the block invalid, or "" if it does not: `first` is the block's first shred's header, `already` where an
earlier marker started (0: none) and `headerId` the parent block's id as the header names it (empty if
there was no header). As Agave's blockstore marks a block dead (`ParentInfo`, SIMD-0337's placement rules),
whether fast leader handover is on or not. -/
def updateWhy (first : Shred.Header) (at_ : Nat) (batch : ByteArray) (length : Nat) (already : Nat) (headerId : ByteArray) : String :=
  let shredParent := first.slot - first.parentOffset
  let parent := Wire.u64 batch 14
  if length < 41 || Wire.u8 batch 13 != 1 then "an UpdateParent marker is malformed"
  else if already != 0 then "the block has a second UpdateParent marker (MultipleUpdateParents)"
  else if first.slot % 4 != 0 then
    s!"an UpdateParent marker in slot {first.slot}, not the first of a leader's window (UpdateParentNotFirstInLeaderWindow)"
  else if at_ == 0 || at_ % 32 != 0 then
    s!"an UpdateParent marker at shred {at_}, not at the start of a set of shreds"
  else if parent >= first.slot || parent > shredParent then
    s!"an UpdateParent marker names slot {parent}, not before the parent the shreds name, {shredParent}"
  else if parent == shredParent && headerId.size == 32 && batch.extract 22 54 == headerId then
    "an UpdateParent marker names the parent the header names (UpdateParentMatchesBlockHeader)"
  else ""

/-- What has been checked of a block's entries, from its first data shred on: how many leading shreds
(their batches all checked), the hash the proof of history has reached, the counts, what the markers said,
and the first entry's hash and mixin (for the link to the parent); or why the block fails. -/
structure Progress where
  shreds : Nat
  hash : ByteArray
  entries : UInt64
  ticks : UInt64
  transactions : UInt64
  signatures : UInt64
  hashes : UInt64
  bytes : UInt64
  parentId : ByteArray
  bankHash : ByteArray
  producer : String
  firstCount : UInt64
  firstMixin : ByteArray
  firstHash : ByteArray
  /-- the hashes the entries checked so far stand for, every entry's (the first's too), against the bound a
  block may stand for (`Entry.maxHashes`): counted across the stretches a block is checked in, before any
  is recomputed, so a leader cannot have more done by cutting its block into more batches -/
  counted : UInt64
  error : String
  /-- fast leader handover: the shred an `UpdateParent` marker starts at (0: none so far), and the parent it
  names (its id is then `parentId`) -/
  update : Nat
  newParent : UInt64
  /-- why the block fails, as found before any `UpdateParent` marker: one that comes after makes it moot
  (empty: nothing failed) -/
  pending : String
  deriving Inhabited

def Progress.none : Progress :=
  ⟨0, ByteArray.empty, 0, 0, 0, 0, 0, 0, ByteArray.empty, ByteArray.empty, "", 0, ByteArray.empty, ByteArray.empty, 0, "", 0, 0, ""⟩

/-- Checks the entries of the data shreds from `st.shreds` up to `upTo` (which must end a batch, or the
block): each transaction's signatures, the proof of history from `st.hash` on (from the first entry's
own hash if `st.hash` is empty), and the block's markers. `first` is the block's first shred's header. A
block's shreds can be checked this way a stretch at a time, as they arrive. What fails before an
`UpdateParent` marker is `pending`, not `error`, and what follows it up to the marker is not looked at;
at the marker the checks start again, the proof of history from the first entry after it (whose hash is
taken on trust: it follows the blockhash of the parent the marker names). -/
def entriesFrom (shreds : Array ByteArray) (upTo : Nat) (st0 : Progress) (first : Shred.Header) : Progress := Id.run do
  let mut hash := st0.hash
  let mut entries := st0.entries
  let mut ticks := st0.ticks
  let mut transactions := st0.transactions
  let mut signatures := st0.signatures
  let mut hashes := st0.hashes
  let mut bytes := st0.bytes
  let mut parentId := st0.parentId
  let mut bankHash := st0.bankHash
  let mut producer := st0.producer
  let mut firstCount := st0.firstCount
  let mut firstMixin := st0.firstMixin
  let mut firstHash := st0.firstHash
  let mut counted := st0.counted
  let mut update := st0.update
  let mut newParent := st0.newParent
  let mut pending := st0.pending
  -- (only the first block of a window can have an `UpdateParent` marker: in another, a failure is final at once)
  let mayUpdate := first.slot % 4 == 0
  for piece in batchesAt shreds st0.shreds upTo do
    let batch := piece.2
    bytes := bytes + batch.size.toUInt64
    if batch.size >= 13 && Wire.u64 batch 0 == 0 then
      -- a block marker instead of entries: version, kind, length, contents
      let length := (Wire.u16 batch 11).toNat
      if Wire.u16 batch 8 != 1 || 13 + length > batch.size then
        if mayUpdate && update == 0 then
          if pending == "" then
            pending := "a block marker is malformed"
        else
          return { st0 with error := "a block marker is malformed" }
      else
      let kind := Wire.u8 batch 10
      if kind == 2 then
        -- fast leader handover: the block starts again here, on the parent the marker names
        let why := updateWhy first piece.1 batch length update (if update == 0 then parentId else ByteArray.empty)
        if why != "" then
          return { st0 with error := why }
        update := piece.1
        newParent := Wire.u64 batch 14
        parentId := batch.extract 22 54
        pending := ""
        hash := ByteArray.empty
        counted := 0
        firstCount := 0
        firstMixin := ByteArray.empty
        firstHash := ByteArray.empty
        bankHash := ByteArray.empty
        producer := ""
      else if pending != "" then
        pure ()
      else if kind == 1 && length >= 41 then
        -- header: the parent slot and the parent block's id
        if Wire.u64 batch 14 != first.slot - first.parentOffset then
          return { st0 with error := "the block's header names a different parent than its shreds" }
        parentId := batch.extract 22 54
      else if kind == 0 && length >= 42 then
        -- footer: bank hash, production time, the producer's name
        bankHash := batch.extract 14 46
        let n := (Wire.u8 batch 54).toNat
        if 55 + n <= batch.size then
          producer := printable (batch.extract 55 (55 + n))
    else if pending != "" then
      -- (what follows a failure, before an `UpdateParent` marker, is not looked at)
      pure ()
    else
     let mut why := ""
     match Entry.parseBatchKeeping batch true with
     | none => why := s!"the entries after entry {entries} do not parse"
     | some (parsed, txs) =>
       let mut txAt := 0
       for e in parsed do
         if e.numHashes > Entry.maxHashes - counted then
           why := s!"entry {entries} takes the block past the {Entry.maxHashes} hashes a slot may stand for"
           break
         counted := counted + e.numHashes
         let mut sigs : Array ByteArray := Array.emptyWithCapacity (e.count * 2)
         let next := txAt + e.count
         if fits : next ≤ txs.size then
           for h : k in [txAt:next] do
             let tx := txs[k]'(Nat.lt_of_lt_of_le h.upper fits)
             if !tx.verify then
               why := s!"a transaction in entry {entries} has an invalid signature"
               break
             for s in tx.signatures do
               sigs := sigs.push s
             signatures := signatures + tx.signatures.size.toUInt64
         else
           why := s!"the entries after entry {entries} do not parse"
           break
         if why != "" then
           break
         txAt := next
         let mixin := Entry.signatureRoot sigs
         -- (the first entry, or the first after an `UpdateParent` marker: what ties the block to its parent)
         if firstHash.size == 0 then
           firstCount := e.numHashes
           firstMixin := mixin
           firstHash := e.hash
         if hash.size == 32 then
           if Entry.expectedWith hash e.numHashes mixin != e.hash then
             why := s!"proof of history breaks at entry {entries}"
             break
           hashes := hashes + e.numHashes
         hash := e.hash
         entries := entries + 1
         transactions := transactions + e.count.toUInt64
         if e.count == 0 then
           ticks := ticks + 1
     if why != "" then
       if mayUpdate && update == 0 then
         pending := why
       else
         return { st0 with error := why }
  return ⟨upTo, hash, entries, ticks, transactions, signatures, hashes, bytes, parentId, bankHash, producer,
    firstCount, firstMixin, firstHash, counted, "", update, newParent, pending⟩

/-- How far a block's data shreds, arriving out of order, can be checked yet (`entriesFrom`). The shreds
`[done, scan)` are known to be here, none of them completing a batch except as `done` already says. Looks on
from there, at each shred once, up to the first that has not arrived. Returns where that is, the next call's
`scan`, and the end of the last batch completed on the way, `done` if none was. Across the arrival of a whole
block, each shred is looked at once, however its leader marks (or does not mark) the ends of its batches. -/
def readyFrom (shreds : Array ByteArray) (done scan : Nat) : Nat × Nat := Id.run do
  let mut upTo := done
  let mut next := shreds.size
  for hi : i in [max done scan:shreds.size] do
    let p := shreds[i]'hi.upper
    if p.size == 0 then
      next := i
      break
    if (Shred.parse p).flags &&& Shred.flagDataComplete != 0 then
      upTo := i + 1
  return (next, upTo)

/-- Checks a block. `shreds` are the data shreds of one slot, in order from
index 0, none missing. `candidates` are the keys the leader may be (back to
back) and `hint` the offset of the likeliest. `previous` is the blockhash
of the parent block, or empty if it is not known, in which case the first
entry's hash is taken on trust and the chain is checked from there.
`previousRoot` is the Merkle root of the parent block's last set of shreds,
which this block's first set must name; empty if not known. With `checked`,
every shred has already been verified against the leader's key (the first
of `candidates`) as it arrived, and only what spans shreds is checked. `pre` is what has been checked of
its entries already (`entriesFrom`, as its shreds arrived): they are checked from there on, its first
entry against `previous` too, and a `pre` that has failed fails the block. -/
def verifyFrom (shreds : Array ByteArray) (candidates : ByteArray) (hint : Nat) (previous previousRoot : ByteArray)
    (checked : Bool) (pre : Progress) : Report := Id.run do
  if empty : shreds.size = 0 then
    return failed "no shreds"
  else
  let start := shreds[0]'(by omega)
  let first := Shred.parse start
  if !first.ok || !first.isData then
    return failed "the first shred is malformed"
  if previousRoot.size == 32 && Shred.chainedRoot start first != previousRoot then
    return failed "the block's first set does not follow the last set of its parent block"
  -- 1-3: Merkle paths, the leader's signature on each set, and the chain of sets
  let mut leaderAt := Wire.bad
  let mut sets := 0
  let mut root := ByteArray.empty
  let mut priorRoot := ByteArray.empty
  let mut setIndex : UInt64 := 0xFFFFFFFFFFFFFFFF
  for hi : i in [0:shreds.size] do
    have : i < shreds.size := hi.upper
    let p := shreds[i]
    let h := Shred.parse p
    if !h.ok || !h.isData || h.slot != first.slot || h.index != i.toUInt64 then
      return failed s!"shred {i} is malformed or out of place"
    -- (shreds checked on arrival need only one root per set, for the chain of sets)
    let r := if checked && h.fecSet == setIndex then root else Shred.merkleRoot p h
    if r.size != 32 then
      return failed s!"shred {i} has an invalid Merkle path"
    if h.fecSet != setIndex then
      -- a new set: its root must be signed by the leader, and it must name the previous set's root
      let at_ := if checked then 0 else signer candidates (if leaderAt != Wire.bad then leaderAt else hint) (p.extract 0 64) r
      if at_ == Wire.bad || (leaderAt != Wire.bad && at_ != leaderAt) then
        return failed s!"the set starting at shred {i} is not signed by {if leaderAt == Wire.bad then "any known node" else "the leader"}"
      leaderAt := at_
      if sets != 0 && Shred.chainedRoot p h != root then
        return failed s!"the set starting at shred {i} does not follow the one before it"
      priorRoot := root
      root := r
      setIndex := h.fecSet
      sets := sets + 1
    else if r != root || p.extract 0 64 != (shreds[i - 1]'(by omega)).extract 0 64 then
      return failed s!"shred {i} does not belong to its set"
  let last := Shred.parse (shreds[shreds.size - 1]'(by omega))
  if last.flags &&& Shred.flagLastInSlot != Shred.flagLastInSlot then
    return failed "the last shred does not end the slot"
  -- 4-6: entries, proof of history, transaction signatures (all of them, or what `pre` has not checked yet)
  if pre.shreds > shreds.size then
    return failed "the entries checked so far run past the block"
  if pre.error != "" then
    return failed pre.error
  -- entries checked before the parent's blockhash was known took the first entry's hash on trust: it is
  -- checked now, as `entriesFrom` checks the first entry when it starts from `previous` (`previous` is the
  -- blockhash of the parent the shreds name: after an `UpdateParent` marker, the first entry follows another
  -- block's, and the entries before the marker do not count; a break there counts only if no marker follows)
  let broken := pre.update == 0 && pre.entries != 0 && previous.size == 32
    && Entry.expectedWith previous pre.firstCount pre.firstMixin != pre.firstHash
  if broken && first.slot % 4 != 0 then
    return failed "proof of history breaks at entry 0"
  let from_ := if pre.update != 0 then pre
    else if pre.entries == 0 then { pre with hash := previous }
    else if broken then { pre with pending := if pre.pending == "" then "proof of history breaks at entry 0" else pre.pending }
    else if previous.size == 32 then { pre with hashes := pre.hashes + pre.firstCount } else pre
  let st := entriesFrom shreds shreds.size from_ first
  if st.error != "" then
    return failed st.error
  if st.pending != "" then
    return failed st.pending
  let leader := if leaderAt < candidates.size then candidates.extract leaderAt (leaderAt + 32) else ByteArray.empty
  return ⟨"", first.slot, (if st.update != 0 then st.newParent else first.slot - first.parentOffset), leader, shreds.size, sets,
    st.entries.toNat, st.ticks.toNat, st.transactions.toNat, st.signatures.toNat, st.hashes, previous.size == 32 && st.update == 0, st.hash, st.bytes.toNat,
    st.parentId, st.bankHash, st.producer, Shred.chainedRoot start first, st.firstCount, st.firstMixin, st.firstHash, st.update⟩

/-- `verifyFrom` with nothing checked yet. -/
def verifyWith (shreds : Array ByteArray) (candidates : ByteArray) (hint : Nat) (previous previousRoot : ByteArray)
    (checked : Bool) : Report :=
  verifyFrom shreds candidates hint previous previousRoot checked Progress.none

/-- Checks a block whose shreds have not been looked at yet. -/
def verify (shreds : Array ByteArray) (candidates : ByteArray) (hint : Nat) (previous previousRoot : ByteArray) : Report :=
  verifyWith shreds candidates hint previous previousRoot false

/-- 32 zero bytes: a parent's blockhash or root not known when a block was saved (see `recorded`). -/
def notRecorded : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity 32
  for _ in [0:32] do
    b := b.push 0
  return b

/-- What a saved block records for a parent's blockhash or root: the value if it is one (32 bytes), else
`notRecorded`, so that the shreds stay at 104 whatever was known. -/
def toRecord (b : ByteArray) : ByteArray := if b.size == 32 then b else notRecorded

/-- A parent's blockhash, or the Merkle root of its last set of shreds, as a saved block records it: all
zeros where it was not known when the block was saved (the node's spool and a replay fetcher save blocks
without their parent), which is taken here as not known (empty), so that the check that needs it is not
made, as for a block fetched without its parent. Any other value is checked. -/
def recorded (b : ByteArray) : ByteArray :=
  if b.size == 32 && b != notRecorded then b else ByteArray.empty

/-- The slot the shreds are of, from the first one's header (0 if it is not a shred this code understands):
what a block that fails its checks is reported as, its `Report` saying nothing of it. -/
def slotOf (shreds : Array ByteArray) : UInt64 :=
  if h : 0 < shreds.size then
    let s := Shred.parse (shreds[0]'h)
    if s.ok then s.slot else 0
  else 0

/-- The shreds of a saved block: its tag, the leader's key (8), the parent's blockhash (40) and the root of
the parent's last set of shreds (72), then the data shreds from 104. -/
def savedShreds (b : ByteArray) : Array ByteArray := Id.run do
  let n := if b.size < 104 then 0 else (b.size - 104) / Shred.dataPayload
  let mut shreds : Array ByteArray := Array.emptyWithCapacity n
  for i in [0:n] do
    shreds := shreds.push (b.extract (104 + Shred.dataPayload * i) (104 + Shred.dataPayload * (i + 1)))
  return shreds

/-- Checks a saved block (`savedShreds`) against the leader recorded with it, and against its parent as far
as that was recorded (`recorded`: what is all zeros is not checked). The report's slot is the shreds' own,
also when a check fails. -/
def checkSaved (b : ByteArray) : Report :=
  if b.size < 104 then failed "not a saved block"
  else
    let shreds := savedShreds b
    let r := verify shreds (b.extract 8 40) 0 (recorded (b.extract 40 72)) (recorded (b.extract 72 104))
    if r.error == "" then r else { r with slot := slotOf shreds }

/-- The blockhash of a block, given its last shreds (from the one after the
last "data complete" mark before the end, to the end): the hash of its last entry. -/
def lastHash (tail : Array ByteArray) : ByteArray :=
  let all := batches tail
  if h : all.size = 0 then ByteArray.empty
  else
    match Entry.parseBatch all[all.size - 1] with
    | none => ByteArray.empty
    | some parsed => if h : parsed.size = 0 then ByteArray.empty else parsed[parsed.size - 1].hash

/-- Does a block follow a parent with this blockhash and this last Merkle
root? The block's first set must name the root, and its first entry's hash
must be the parent's blockhash carried forward. -/
def follows (parentHash parentRoot firstChained : ByteArray) (firstCount : UInt64) (firstMixin firstHash : ByteArray) : Bool :=
  firstChained == parentRoot && Entry.expectedWith parentHash firstCount firstMixin == firstHash

/-- `follows` for a block with an `UpdateParent` marker (`Report.update`): its first entry after the marker
must be the parent's blockhash carried forward; its first set names the root of another block (the parent
the shreds name), which ties it to nothing, as Agave checks no chained root under Alpenglow's block ids. -/
def followsUpdated (parentHash : ByteArray) (firstCount : UInt64) (firstMixin firstHash : ByteArray) : Bool :=
  Entry.expectedWith parentHash firstCount firstMixin == firstHash

/-- What a block says, for executing it: its transactions in order, and its footer. -/
structure Contents where
  error : String
  transactions : Array Tx.Transaction
  /-- the hash of the last entry: the block's blockhash -/
  blockhash : ByteArray
  /-- from the footer: the bank hash the leader computed, when the block was produced (nanoseconds), and the certificates that follow -/
  bankHash : ByteArray
  producedAt : UInt64
  certificates : ByteArray
  /-- from the header: the id of the block this one is built on (from the `UpdateParent` marker, if it has one) -/
  parentId : ByteArray
  /-- fast leader handover: the shred an `UpdateParent` marker starts at (0: none), and the parent it names.
  With one, the block is what follows it: `transactions` and the footer are those after it. -/
  update : Nat
  newParent : UInt64
  deriving Inhabited

/-- Reads a block's transactions and footer out of its data shreds (all of them, in order). Only an
`UpdateParent` marker's place (`updateWhy`) is checked here: with one, what comes before it is not read
(and what fails to parse there does not count), and the block is what follows it. -/
def contents (shreds : Array ByteArray) : Contents := Id.run do
  let mut transactions : Array Tx.Transaction := Array.emptyWithCapacity 512
  let mut blockhash := ByteArray.empty
  let mut bankHash := ByteArray.empty
  let mut producedAt : UInt64 := 0
  let mut certificates := ByteArray.empty
  let mut parentId := ByteArray.empty
  let mut update := 0
  let mut newParent : UInt64 := 0
  let mut pending := ""
  let first := if h : 0 < shreds.size then Shred.parse (shreds[0]'h) else Shred.malformed
  let mayUpdate := first.ok && first.slot % 4 == 0
  for piece in batchesAt shreds 0 shreds.size do
    let batch := piece.2
    if batch.size >= 13 && Wire.u64 batch 0 == 0 then
      let length := (Wire.u16 batch 11).toNat
      if Wire.u16 batch 8 != 1 || 13 + length > batch.size then
        if mayUpdate && update == 0 then
          if pending == "" then
            pending := "a block marker is malformed"
        else
          return ⟨"a block marker is malformed", transactions, blockhash, bankHash, 0, certificates, parentId, update, newParent⟩
      else if Wire.u8 batch 10 == 2 then
        let why := updateWhy first piece.1 batch length update (if update == 0 then parentId else ByteArray.empty)
        if why != "" then
          return ⟨why, transactions, blockhash, bankHash, 0, certificates, parentId, update, newParent⟩
        -- the block starts again: nothing before the marker is executed
        update := piece.1
        newParent := Wire.u64 batch 14
        parentId := batch.extract 22 54
        transactions := Array.emptyWithCapacity 512
        blockhash := ByteArray.empty
        bankHash := ByteArray.empty
        producedAt := 0
        certificates := ByteArray.empty
        pending := ""
      else if pending != "" then
        pure ()
      else
      if Wire.u8 batch 10 == 1 && length >= 41 then
        parentId := batch.extract 22 54
      if Wire.u8 batch 10 == 0 && length >= 42 then
        bankHash := batch.extract 14 46
        producedAt := Wire.u64 batch 46
        let n := (Wire.u8 batch 54).toNat
        if 55 + n <= 13 + length then
          certificates := batch.extract (55 + n) (13 + length)
    else if pending != "" then
      pure ()
    else
      -- the batch's transactions as parsing it found them, rather than parsed again from each entry's start
      match Entry.parseBatchKeeping batch true with
      | none =>
        if mayUpdate && update == 0 then
          pending := "the entries do not parse"
        else
          return ⟨"the entries do not parse", transactions, blockhash, bankHash, 0, certificates, parentId, update, newParent⟩
      | some (parsed, txs) =>
        for tx in txs do
          transactions := transactions.push tx
        if h : parsed.size ≠ 0 then
          blockhash := parsed[parsed.size - 1].hash
  if pending != "" then
    return ⟨pending, transactions, blockhash, bankHash, 0, certificates, parentId, update, newParent⟩
  return ⟨"", transactions, blockhash, bankHash, producedAt, certificates, parentId, update, newParent⟩

/-- The block a block is built on, from its shreds and what they say (`contents`): the parent the shreds
name and the id the header names, or with an `UpdateParent` marker, the parent that names. -/
def parentOf (shreds : Array ByteArray) (c : Contents) : UInt64 :=
  if c.update != 0 then c.newParent
  else if h : 0 < shreds.size then
    let first := Shred.parse (shreds[0]'h)
    first.slot - first.parentOffset
  else 0

/-- The Merkle root of the set a shred belongs to. -/
def rootOf (shred : ByteArray) : ByteArray := Shred.merkleRoot shred (Shred.parse shred)

/-- A verified set is its 32-byte Merkle root followed by the leader's 64-byte signature.
For the same root, every shred must carry that very signature, as in whole-block verification. -/
@[inline] def matchesSetRoot (entry root : ByteArray) : Bool := Wire.eqAt entry 0 root 0 32

@[inline] def matchesSetSignature (entry shred : ByteArray) : Bool := Wire.eqAt entry 32 shred 0 64

/-- Whether a shred that came by repair is `leader`'s: the root of the set it belongs to is signed by
the leader, as one from turbine must be. A signature is checked once for each root: `signed` holds the
verified root and signature of each set. With no leader known (`leader` not 32 bytes) every shred is
taken, to be checked whole with the block. -/
def fromLeader (leader : ByteArray) (signed : Array ByteArray) (shred : ByteArray) : Bool × Array ByteArray := Id.run do
  if leader.size != 32 then
    return (true, signed)
  let root := rootOf shred
  if root.size != 32 || shred.size < 64 then
    return (false, signed)
  for entry in signed do
    if matchesSetRoot entry root then
      return (matchesSetSignature entry shred, signed)
  let signature := shred.extract 0 64
  if Ed25519.verify leader signature root then
    return (true, signed.push (root ++ signature))
  return (false, signed)

/-- The tree of a block's id (`id`), every level, the root last: what proofs of its parts are made from. -/
def idTree (shreds : Array ByteArray) (parent : UInt64) (parentId : ByteArray) : Array ByteArray := Id.run do
  let sets := (shreds.size + 31) / 32
  let mut leaves : Array ByteArray := Array.emptyWithCapacity (sets + 1)
  for h : k in [0:sets] do
    have : k < sets := h.upper
    leaves := leaves.push (rootOf shreds[32 * k])
  leaves := leaves.push (Sha256.hash (Fast.push32 (Fast.push64 (ByteArray.emptyWithCapacity 44) parent ++ parentId) sets.toUInt64))
  return Shred.tree leaves

/-- A block's id, which votes and certificates name it by: the root of a Merkle tree over the roots of
its sets of 32 shreds and, last, a leaf that says what it is built on (the parent's slot and id) and
how many sets there are. -/
def id (shreds : Array ByteArray) (parent : UInt64) (parentId : ByteArray) : ByteArray :=
  let nodes := idTree shreds parent parentId
  if h : 0 < nodes.size then nodes[nodes.size - 1] else ByteArray.empty

/-! ## Making a block

A leader's block is a stream of pieces, each cut into shreds on its own: a header naming the parent, the
entry batches, a footer with the bank hash, and one tick to end it. -/

/-- A block marker: an empty entry count, the marker's version, its kind and length, and its contents
after their own version. -/
def marker (kind : UInt8) (contents : ByteArray) : ByteArray :=
  Fast.push16 ((Fast.push16 (Fast.push64 (ByteArray.emptyWithCapacity 64) 0) 1).push kind) (contents.size + 1).toUInt64
    ++ (ByteArray.empty.push 1) ++ contents

/-- The header: the block's parent and the parent's id. -/
def header (parent : UInt64) (parentId : ByteArray) : ByteArray :=
  marker 1 (Fast.push64 (ByteArray.emptyWithCapacity 40) parent ++ parentId)

/-- Fast leader handover's `UpdateParent` marker (SIMD-0337): the parent the block goes on from, and its id.
It goes at the start of a piece, and so of a set of shreds (`make`), only in the first block of a window. -/
def updateParent (parent : UInt64) (parentId : ByteArray) : ByteArray :=
  marker 2 (Fast.push64 (ByteArray.emptyWithCapacity 40) parent ++ parentId)

/-- The footer: the bank hash after the block, when it was made (nanoseconds), the producer's name, and the
certificates, as `Alpenglow.parse` reads them (three absent ones are three zero bytes). -/
def footer (bankHash : ByteArray) (time : UInt64) (producer certificates : ByteArray) : ByteArray :=
  marker 0 (Fast.push64 bankHash time ++ (ByteArray.empty.push producer.size.toUInt8) ++ producer ++ certificates)

/-- A batch of entries, one for each group of transactions (each as it is sent), chained on from the hash
`previous`; an empty group is a tick. Every entry counts one hash, as under Alpenglow. Returns the batch and
the last entry's hash. -/
def entries (previous : ByteArray) (groups : Array (Array ByteArray)) : ByteArray × ByteArray := Id.run do
  let mut out := Fast.push64 (ByteArray.emptyWithCapacity 65536) groups.size.toUInt64
  let mut hash := previous
  for g in groups do
    let mut signatures : Array ByteArray := Array.emptyWithCapacity (2 * g.size)
    for tx in g do
      for s in (Tx.parseAt tx 0).1.signatures do
        signatures := signatures.push s
    hash := Entry.expected hash 1 signatures
    out := Fast.push64 (Fast.push64 out 1 ++ hash) g.size.toUInt64
    for tx in g do
      out := out ++ tx
  return (out, hash)

/-- A block's shreds: `pieces` (made as above, the footer last), each cut by `Shred.make`, then the tick
that ends the slot after `blockhash`, the hash of the last entry. The shreds of the pieces up to the
footer say that none of the slot's 64 ticks has passed; the footer and the tick, that all have. The first
set chains to `chained`, the root of the parent's last set. Returns the shreds and the blockhash. -/
def make (seed key : ByteArray) (slot parent version : UInt64) (chained blockhash : ByteArray) (pieces : Array ByteArray) :
    Array ByteArray × ByteArray := Id.run do
  let (tick, hash) := entries blockhash #[#[]]
  let mut out : Array ByteArray := Array.emptyWithCapacity 512
  let mut root := chained
  let mut index : UInt64 := 0
  for h : k in [0:pieces.size + 1] do
    let piece := if h : k < pieces.size then pieces[k] else tick
    let (shreds, r) := Shred.make seed key slot parent version (if k + 1 >= pieces.size then 64 else 0) index
      (k == pieces.size) root piece
    for p in shreds do
      out := out.push p
    root := r
    index := index + (shreds.size / 2).toUInt64
  return (out, hash)

end Block
