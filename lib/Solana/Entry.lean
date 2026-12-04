import Crypto.Sha256
import Solana.Transaction

/-!
# Entries and proof of history

A block is a list of **entries**. Each entry says how many times the
previous entry's hash was hashed again to get here, and gives the resulting
hash; if it carries transactions, the last step mixes them in. Recomputing
the chain proves the entries were produced in this order, with this much
hashing between them: a clock made of SHA-256.

    hash = sha256(sha256(... sha256(previous) ...))        `numHashes` times, for an entry with no transactions
    hash = sha256(that, one step earlier ‖ mixin)          for an entry with transactions

where the mixin is the root of a Merkle tree over the signatures of the
entry's transactions.
-/

namespace Entry

structure Entry where
  numHashes : UInt64
  hash : ByteArray
  /-- where its transactions start and end in the batch it was parsed from -/
  start : Nat
  stop : Nat
  count : Nat
  deriving Inhabited

/-- Parses a batch of entries: a count, then each entry (hash count, hash, a
count of transactions, the transactions), possibly followed by zero padding.
Returns `none` if it is malformed. Finding where each entry ends means parsing its
transactions; with `keep` they come back too, every entry's in order (`Block.contents`
takes them from here instead of parsing them a second time), and without it none do. -/
def parseBatchKeeping (b : ByteArray) (keep : Bool) : Option (Array Entry × Array Tx.Transaction) := Id.run do
  let n := Wire.u64 b 0
  if b.size < 8 || n > b.size.toUInt64 then
    return none
  let mut out : Array Entry := Array.emptyWithCapacity n.toNat
  let mut txs : Array Tx.Transaction := Array.emptyWithCapacity (if keep then 64 else 0)
  let mut o := 8
  for _ in [0:n.toNat] do
    if b.size < 48 || o > b.size - 48 then
      return none
    let count := Wire.u64 b (o + 40)
    if count > b.size.toUInt64 then
      return none
    let start := o + 48
    let mut q := start
    for _ in [0:count.toNat] do
      let (tx, next) := Tx.parseAt b q
      if tx.error != "" || !(Wire.ok next) then
        return none
      if keep then
        txs := txs.push tx
      q := next
    out := out.push ⟨Wire.u64 b o, b.extract (o + 8) (o + 40), start, q, count.toNat⟩
    o := q
  -- some producers pad each batch with zeros to fill its last shreds
  for h : i in [o:b.size] do
    if b[i] != 0 then
      return none
  return some (out, txs)

/-- `parseBatchKeeping` without the transactions. -/
def parseBatch (b : ByteArray) : Option (Array Entry) :=
  match parseBatchKeeping b false with
  | none => none
  | some (out, _) => some out

/-- `sha256` applied `n` times. -/
def iterate (h : ByteArray) (n : UInt64) : ByteArray := Id.run do
  let mut x := h
  let mut left := n
  while left != 0 do
    x := Sha256.hash x
    left := left - 1
  return x

/-- The Merkle root of signatures: leaves are `sha256(0 ‖ signature)`, inner
nodes `sha256(1 ‖ left ‖ right)`, and a level with an odd number of nodes
pairs its last node with itself. -/
def signatureRoot (signatures : Array ByteArray) : ByteArray := Id.run do
  let mut level : Array ByteArray := Array.emptyWithCapacity signatures.size
  for s in signatures do
    level := level.push (Sha256.hash ((ByteArray.empty.push 0) ++ s))
  while level.size > 1 do
    let mut next : Array ByteArray := Array.emptyWithCapacity ((level.size + 1) / 2)
    for h : i in [0:(level.size + 1) / 2] do
      have : i < (level.size + 1) / 2 := h.upper
      let left := level[2 * i]
      let right := if h : 2 * i + 1 < level.size then level[2 * i + 1] else left
      next := next.push (Sha256.hash ((ByteArray.empty.push 1) ++ left ++ right))
    level := next
  return if h : 0 < level.size then level[0] else ByteArray.empty

/-- The most hashes the entries of one block may stand for, together. A slot has 64 ticks, and the
entries up to each tick stand for `hashes_per_tick` hashes between them: 62,500 on mainnet since the
last of the features that raised it, so 4,000,000 a slot (under Alpenglow a block stands for about one
hash an entry). An entry's count is read from the block before it is hashed, so a count past this
must be refused before the work, not found wrong after it. -/
def maxHashes : UInt64 := 4000000

/-- The hash an entry must have, given the hash before it and what its
transactions mix in (the root of their signatures; empty for an entry with none).
Empty, matching no entry, for a count past `maxHashes`, which no block may have. -/
def expectedWith (previous : ByteArray) (numHashes : UInt64) (mixin : ByteArray) : ByteArray :=
  if numHashes > maxHashes then ByteArray.empty
  else if numHashes == 0 && mixin.size == 0 then previous
  else
    let before := iterate previous (if numHashes == 0 then 0 else numHashes - 1)
    if mixin.size == 0 then Sha256.hash before else Sha256.hash (before ++ mixin)

/-- The hash an entry must have, given the hash before it and the signatures of its transactions. -/
def expected (previous : ByteArray) (numHashes : UInt64) (signatures : Array ByteArray) : ByteArray :=
  expectedWith previous numHashes (signatureRoot signatures)

end Entry
