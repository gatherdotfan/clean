import Sys
import Solana.Block
import Encoding.Base58

/-! What `Block.contents` costs on a real mainnet block (the decode `RunReplay.savedBlock` does for every
block it executes), and whether it still says the same.

    decode [BLOCK] [ROUNDS] [WHAT]

BLOCK defaults to `tests/blocks/mainnet-474319150.block` (320 data shreds, 183 transactions).

First the check: for every prefix of the block's shreds (0 to all of them), `Block.contents` must give what
`reference` gives, the decode as it was written before it took the transactions from `Entry.parseBatch`:
the same error, blockhash, bank hash, production time, certificates, parent id and transactions, each
transaction compared field by field and by its serialized bytes. Prints a digest of all of it, to compare
two builds by, and stops if anything differs.

Then the timing: `Block.contents` over all the shreds, in memory as `savedBlock` has them, ROUNDS
(default 2000) times, and `Entry.parseBatch` alone over every batch as many times (what `Block.entriesFrom`
and `Block.lastHash` still call). Prints nanoseconds per call for each. WHAT is `all` (the default), or
`contents` or `parse` to time only that one, or `none` to time nothing. With anything but `all` the check is
skipped, so that `perf stat` counts the timed work alone: the difference between two values of ROUNDS gives
the instructions per call. -/

/-- `Block.contents` as it was: parse each batch, then parse each entry's transactions again. -/
def reference (shreds : Array ByteArray) : Block.Contents := Id.run do
  let mut transactions : Array Tx.Transaction := Array.emptyWithCapacity 512
  let mut blockhash := ByteArray.empty
  let mut bankHash := ByteArray.empty
  let mut producedAt : UInt64 := 0
  let mut certificates := ByteArray.empty
  let mut parentId := ByteArray.empty
  for batch in Block.batches shreds do
    if batch.size >= 13 && Wire.u64 batch 0 == 0 then
      let length := (Wire.u16 batch 11).toNat
      if Wire.u16 batch 8 != 1 || 13 + length > batch.size then
        return ⟨"a block marker is malformed", transactions, blockhash, bankHash, 0, certificates, parentId, 0, 0⟩
      if Wire.u8 batch 10 == 1 && length >= 41 then
        parentId := batch.extract 22 54
      if Wire.u8 batch 10 == 0 && length >= 42 then
        bankHash := batch.extract 14 46
        producedAt := Wire.u64 batch 46
        let n := (Wire.u8 batch 54).toNat
        if 55 + n <= 13 + length then
          certificates := batch.extract (55 + n) (13 + length)
    else
      match Entry.parseBatch batch with
      | none => return ⟨"the entries do not parse", transactions, blockhash, bankHash, 0, certificates, parentId, 0, 0⟩
      | some parsed =>
        for e in parsed do
          let mut o := e.start
          for _ in [0:e.count] do
            let (tx, next) := Tx.parseAt batch o
            o := next
            transactions := transactions.push tx
          blockhash := e.hash
  return ⟨"", transactions, blockhash, bankHash, producedAt, certificates, parentId, 0, 0⟩

def num (b : ByteArray) (n : Nat) : ByteArray := Wire.putU64 b n.toUInt64

/-- Every field of a transaction, as bytes: equal bytes, equal transactions. -/
def txBytes (tx : Tx.Transaction) : ByteArray := Id.run do
  let m := tx.message
  let mut b := num ByteArray.empty tx.signatures.size
  for s in tx.signatures do
    b := num b s.size ++ s
  b := num b tx.signed.size ++ tx.signed
  b := num b tx.error.utf8ByteSize ++ tx.error.toUTF8
  b := num (num (num (num b (if m.versioned then 1 else 0)) m.signers) m.readonlySigned) m.readonlyUnsigned
  b := num b m.keys.size
  for k in m.keys do
    b := num b k.size ++ k
  b := num b m.blockhash.size ++ m.blockhash
  b := num b m.instructions.size
  for ix in m.instructions do
    b := num b ix.program
    b := num b ix.accounts.size ++ ix.accounts
    b := num b ix.data.size ++ ix.data
  b := num b m.lookups.size
  for l in m.lookups do
    b := num b l.table.size ++ l.table
    b := num b l.writable.size ++ l.writable
    b := num b l.readonly.size ++ l.readonly
  b := num b (if m.v1 then 1 else 0)
  b := num b m.config.size ++ m.config
  let s := tx.serialize
  return num b s.size ++ s

def contentsBytes (c : Block.Contents) : ByteArray := Id.run do
  let mut b := num ByteArray.empty c.error.utf8ByteSize ++ c.error.toUTF8
  b := num b c.blockhash.size ++ c.blockhash
  b := num b c.bankHash.size ++ c.bankHash
  b := Wire.putU64 b c.producedAt
  b := num b c.certificates.size ++ c.certificates
  b := num b c.parentId.size ++ c.parentId
  b := num b c.transactions.size
  for tx in c.transactions do
    b := b ++ txBytes tx
  return b

/-- Nanoseconds per round, from microsecond clock readings. -/
def per (a b : UInt64) (rounds : Nat) : Nat := (b - a).toNat * 1000 / rounds

def main : IO Unit := do
  let path := if (← Sys.argc) > 1 then ← Sys.arg 1 else "tests/blocks/mainnet-474319150.block"
  let rounds := if (← Sys.argc) > 2 then (← Sys.arg 2).toNat! else 2000
  let what := if (← Sys.argc) > 3 then ← Sys.arg 3 else "all"
  let file ← IO.FS.readBinFile path
  let mut shreds : Array ByteArray := Array.emptyWithCapacity 512
  for i in [0:(file.size - 104) / Shred.dataPayload] do
    shreds := shreds.push (file.extract (104 + Shred.dataPayload * i) (104 + Shred.dataPayload * (i + 1)))
  -- every prefix: the same as the reference, field by field
  if what == "all" then
    let mut digest := Sha256.hash ByteArray.empty
    let mut errors := 0
    let mut prefix_ : Array ByteArray := Array.emptyWithCapacity 512
    for k in [0:shreds.size + 1] do
      if k > 0 then
        prefix_ := prefix_.push shreds[k - 1]!
      let got := contentsBytes (Block.contents prefix_)
      if got != contentsBytes (reference prefix_) then
        IO.println s!"DIFFERS from the reference at prefix {k}"
        IO.Process.exit 1
      if (Block.contents prefix_).error != "" then
        errors := errors + 1
      digest := Sha256.hash (digest ++ got)
    let all := Block.contents shreds
    IO.println s!"{shreds.size} shreds, {all.transactions.size} transactions; {shreds.size + 1} prefixes equal to the reference ({errors} of them errors); digest {Base58.encode digest}"
  -- the timing: contents over the shreds in memory, then parseBatch alone over the joined batches
  let batches := Block.batches shreds
  let mut sink := 0
  let t0 ← Sys.nowUs
  for _ in [0:(if what == "all" || what == "contents" then rounds else 0)] do
    sink := sink + (Block.contents shreds).transactions.size
  let t1 ← Sys.nowUs
  for _ in [0:(if what == "all" || what == "parse" then rounds else 0)] do
    for b in batches do
      if Wire.u64 b 0 != 0 then
        match Entry.parseBatch b with
        | none => pure ()
        | some p => sink := sink + p.size
  let t2 ← Sys.nowUs
  IO.println s!"contents_ns={per t0 t1 rounds} parseBatch_ns={per t1 t2 rounds} rounds={rounds} sink={sink}"
