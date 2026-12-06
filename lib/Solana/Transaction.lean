import Crypto.Ed25519
import Solana.Wire

/-!
# Transactions

A Solana transaction is a list of signatures and a *message*: the accounts
involved, a recent blockhash, and instructions that refer to those accounts
by position. This file builds messages from instructions, signs them, and
reads and writes the wire format, for both legacy messages and version 0
messages (which can also name accounts through address lookup tables).

Nothing here executes anything; `Solana.Bank` does that.
-/

namespace Tx

/-- An account as an instruction refers to it. -/
structure Key where
  key : ByteArray
  signer : Bool
  writable : Bool
  deriving Inhabited

/-- An instruction as written: which program, on which accounts, with what data. -/
structure Instruction where
  program : ByteArray
  accounts : Array Key
  data : ByteArray
  deriving Inhabited

/-- An instruction as a message stores it: accounts are positions in the
message's list of keys, one byte each. -/
structure Compiled where
  program : Nat
  accounts : ByteArray
  data : ByteArray
  deriving Inhabited

/-- Accounts a version 0 message takes from an on-chain table: the table's
address, and positions in it of the accounts wanted writable and read-only. -/
structure Lookup where
  table : ByteArray
  writable : ByteArray
  readonly : ByteArray
  deriving Inhabited

/-- The signed part of a transaction. The first `signers` keys sign; of
those the last `readonlySigned` are read-only, and of the rest the last
`readonlyUnsigned` are read-only. The first key pays the fee. -/
structure Message where
  versioned : Bool
  signers : Nat
  readonlySigned : Nat
  readonlyUnsigned : Nat
  keys : Array ByteArray
  blockhash : ByteArray
  instructions : Array Compiled
  lookups : Array Lookup
  /-- The newer "v1" layout: header first, signatures last, no lookup tables, and the compute budget
  given in the message itself (`config`) instead of by instructions. -/
  v1 : Bool
  /-- For v1: a mask saying which settings follow (priority fee, unit limit, loaded data limit, heap size), then the settings. -/
  config : ByteArray
  deriving Inhabited

/-- A transaction. `signed` is the serialized message, the bytes the
signatures are over. `error` is non-empty if it could not be parsed. -/
structure Transaction where
  signatures : Array ByteArray
  message : Message
  signed : ByteArray
  error : String
  deriving Inhabited

-- ------------------------------------------------------------------ building

/-- True when `a` sorts before `b`, comparing bytes from the first. -/
def before (a b : ByteArray) : Bool := Id.run do
  for i in [0:a.size] do
    if i >= b.size then
      return false
    if a[i]! != b[i]! then
      return a[i]! < b[i]!
  return a.size < b.size

def position (keys : Array ByteArray) (key : ByteArray) : Nat := Id.run do
  for i in [0:keys.size] do
    if keys[i]! == key then
      return i
  return keys.size

/-- Compiles instructions into a legacy message with `payer` paying the fee.

Every account mentioned gets one entry, with the strongest rights any
instruction gives it. The order is the one the format requires (writable
signers, read-only signers, writable others, read-only others) and, within
each group, by address, as Solana's own SDK orders them, so that the same
instructions always give the same bytes and therefore the same signature.

An instruction names its accounts by position, one byte each, so a message
reaches at most 256 accounts. Instructions that name more get a message with
all their accounts and none of the instructions, which `sign` refuses (Agave's
compiler fails there too, with `AccountIndexOverflow`: solana-message 4.6.0,
src/account_keys.rs:131-133). -/
def compile (payer : ByteArray) (instructions : Array Instruction) (blockhash : ByteArray) : Message := Id.run do
  -- every key once, with bit 0 = signer, bit 1 = writable
  let mut keys : Array ByteArray := #[payer]
  let mut rights : Array UInt64 := #[3]
  for ix in instructions do
    if position keys ix.program == keys.size then
      keys := keys.push ix.program
      rights := rights.push 0
    for a in ix.accounts do
      let bits : UInt64 := (if a.signer then 1 else 0) ||| (if a.writable then 2 else 0)
      let at_ := position keys a.key
      if at_ == keys.size then
        keys := keys.push a.key
        rights := rights.push bits
      else
        rights := rights.set! at_ (rights[at_]! ||| bits)
  -- the payer stays first; the rest are sorted by group, then by address
  let mut order : Array ByteArray := #[payer]
  let mut counts : Array Nat := #[1, 0, 0, 0]
  let groups : Array UInt64 := #[3, 1, 2, 0]
  for g in [0:4] do
    let mut group : Array ByteArray := Array.emptyWithCapacity keys.size
    for i in [1:keys.size] do
      if rights[i]! == groups[g]! then
        -- insertion sort: these lists are short
        group := group.push keys[i]!
        let mut j := group.size - 1
        while j > 0 && before group[j]! group[j - 1]! do
          let moved := group[j]!
          group := group.set! j group[j - 1]!
          group := group.set! (j - 1) moved
          j := j - 1
    counts := counts.set! g (counts[g]! + group.size)
    for key in group do
      order := order.push key
  if order.size > 256 then
    return ⟨false, counts[0]! + counts[1]!, counts[1]!, counts[3]!, order, blockhash, Array.emptyWithCapacity 0,
      Array.emptyWithCapacity 0, false, ByteArray.empty⟩
  let mut compiled : Array Compiled := Array.emptyWithCapacity instructions.size
  for ix in instructions do
    let mut indexes := ByteArray.emptyWithCapacity ix.accounts.size
    for a in ix.accounts do
      indexes := indexes.push (position order a.key).toUInt8
    compiled := compiled.push ⟨position order ix.program, indexes, ix.data⟩
  return ⟨false, counts[0]! + counts[1]!, counts[1]!, counts[3]!, order, blockhash, compiled, Array.emptyWithCapacity 0, false, ByteArray.empty⟩

-- --------------------------------------------------------------- wire format

def Message.serialize (m : Message) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity 512
  if m.v1 then
    -- the layout `parseV1` reads, as Agave writes it (solana-message 4.6.0, src/versions/v1/message.rs:566-615):
    -- `config` is the settings mask, then the settings
    b := (((b.push 0x81).push m.signers.toUInt8).push m.readonlySigned.toUInt8).push m.readonlyUnsigned.toUInt8
    b := b ++ m.config.extract 0 4 ++ m.blockhash
    b := (b.push m.instructions.size.toUInt8).push m.keys.size.toUInt8
    for key in m.keys do
      b := b ++ key
    b := b ++ m.config.extract 4 m.config.size
    for ix in m.instructions do
      b := Wire.putU16 ((b.push ix.program.toUInt8).push ix.accounts.size.toUInt8) ix.data.size.toUInt64
    for ix in m.instructions do
      b := b ++ ix.accounts ++ ix.data
    return b
  if m.versioned then
    b := b.push 0x80
  b := ((b.push m.signers.toUInt8).push m.readonlySigned.toUInt8).push m.readonlyUnsigned.toUInt8
  b := Wire.putVarint b m.keys.size.toUInt64
  for key in m.keys do
    b := b ++ key
  b := b ++ m.blockhash
  b := Wire.putVarint b m.instructions.size.toUInt64
  for ix in m.instructions do
    b := b.push ix.program.toUInt8
    b := Wire.putVarint b ix.accounts.size.toUInt64 ++ ix.accounts
    b := Wire.putVarint b ix.data.size.toUInt64 ++ ix.data
  if m.versioned then
    b := Wire.putVarint b m.lookups.size.toUInt64
    for l in m.lookups do
      b := b ++ l.table
      b := Wire.putVarint b l.writable.size.toUInt64 ++ l.writable
      b := Wire.putVarint b l.readonly.size.toUInt64 ++ l.readonly
  return b

def Transaction.serialize (tx : Transaction) : ByteArray := Id.run do
  if tx.message.v1 then
    -- the newer layout: the message, then the signatures with no count
    let mut b := tx.signed
    for sig in tx.signatures do
      b := b ++ sig
    return b
  let mut b := Wire.putVarint (ByteArray.emptyWithCapacity (tx.signed.size + 200)) tx.signatures.size.toUInt64
  for sig in tx.signatures do
    b := b ++ sig
  return b ++ tx.signed

/-- Signs a message. `seeds` are Ed25519 private keys (32-byte seeds), in any
order; each is matched to the signer position holding its public key. A
position with no key gets an all-zero signature, which will not verify.
A message that names more accounts than one-byte positions reach, or whose
counts do not fit their bytes, cannot be written: it gets no signatures and
an `error`. -/
def sign (m : Message) (seeds : Array ByteArray) : Transaction := Id.run do
  let mut reach := m.keys.size <= 256 && m.signers <= 255 && m.readonlySigned <= 255 && m.readonlyUnsigned <= 255
  for ix in m.instructions do
    if ix.program >= 256 then
      reach := false
  if !reach then
    return ⟨Array.emptyWithCapacity 0, m, ByteArray.empty,
      s!"the message cannot be written: its positions and counts are one byte each, and it names {m.keys.size} accounts"⟩
  let signed := m.serialize
  let mut signatures : Array ByteArray := Array.emptyWithCapacity m.signers
  for i in [0:m.signers] do
    let mut sig := ByteArray.emptyWithCapacity 64
    for seed in seeds do
      let pk := Ed25519.publicKey seed
      if i < m.keys.size && pk == m.keys[i]! then
        sig := Ed25519.sign seed pk signed
    if sig.size != 64 then
      sig := ByteArray.emptyWithCapacity 64
      for _ in [0:64] do
        sig := sig.push 0
    signatures := signatures.push sig
  return ⟨signatures, m, signed, ""⟩

/-- True when every signature is a valid signature of the message by the key in its position. -/
def Transaction.verify (tx : Transaction) : Bool := Id.run do
  if h : tx.signatures.size ≠ tx.message.signers ∨ tx.signatures.size > tx.message.keys.size then
    return false
  else
  for hi : i in [0:tx.signatures.size] do
    have : i < tx.signatures.size := hi.upper
    if !(Ed25519.verify tx.message.keys[i] tx.signatures[i] tx.signed) then
      return false
  return true

def failed (why : String) : Transaction :=
  ⟨Array.emptyWithCapacity 0, ⟨false, 0, 0, 0, Array.emptyWithCapacity 0, ByteArray.empty, Array.emptyWithCapacity 0,
    Array.emptyWithCapacity 0, false, ByteArray.empty⟩, ByteArray.empty, why⟩

/-- Reads a short vector of bytes at `o`: a length, then that many bytes.
Returns the offset after it, or `Wire.bad`. -/
def afterBytes (b : ByteArray) (o : Nat) : Nat :=
  Wire.skipN b (Wire.skipVarint b o) (Wire.varint b o) 1

def bytesAt (b : ByteArray) (o : Nat) : ByteArray :=
  let start := Wire.skipVarint b o
  let stop := afterBytes b o
  if Wire.ok stop then b.extract start stop else ByteArray.empty

-- These fields are common to many messages and never change.
private def noBytes : ByteArray := ByteArray.empty
private def noLookups : Array Lookup := Array.emptyWithCapacity 0
private def noSettings : ByteArray := Wire.putU32 (ByteArray.emptyWithCapacity 4) 0

@[inline] private def fieldBytes (b : ByteArray) (start stop : Nat) : ByteArray :=
  if start == stop then noBytes else b.extract start stop

/-- Parses a "v1" transaction (the first byte is 0x81). Unlike the older
layouts it starts with the message and ends with the signatures, uses
fixed-width counts, and carries its compute budget in the message:

    0x81 · header (3) · settings mask (4) · blockhash (32) · instruction count (1) · address count (1)
    · addresses · settings · per instruction: program, account count, data length (4)
    · per instruction: account indexes, data · signatures -/
def parseV1 (b : ByteArray) (at_ : Nat) : Transaction × Nat := Id.run do
  if b.size < 42 || at_ > b.size - 42 then
    return (failed "the message header is truncated", Wire.bad)
  let signers := (Wire.u8 b (at_ + 1)).toNat
  let mask := Wire.u32 b (at_ + 4)
  let ixCount := (Wire.u8 b (at_ + 40)).toNat
  let keyCount := (Wire.u8 b (at_ + 41)).toNat
  -- the settings present: a priority fee is two words, the others one each
  let settings := (if mask &&& 3 != 0 then 8 else 0) + (if mask &&& 4 != 0 then 4 else 0)
    + (if mask &&& 8 != 0 then 4 else 0) + (if mask &&& 16 != 0 then 4 else 0)
  let keysAt := at_ + 42
  let headersAt := keysAt + 32 * keyCount + settings
  let mut o := headersAt + 4 * ixCount
  if mask >= 32 || (mask &&& 3 != 0 && mask &&& 3 != 3) || signers == 0 || signers > keyCount || o > b.size then
    return (failed "the message is malformed", Wire.bad)
  let mut keys : Array ByteArray := Array.emptyWithCapacity keyCount
  for i in [0:keyCount] do
    keys := keys.push (b.extract (keysAt + 32 * i) (keysAt + 32 * i + 32))
  let mut instructions : Array Compiled := Array.emptyWithCapacity ixCount
  for i in [0:ixCount] do
    let h := headersAt + 4 * i
    let accounts := (Wire.u8 b (h + 1)).toNat
    let dataLen := (Wire.u16 b (h + 2)).toNat
    if o > b.size || o + accounts + dataLen > b.size then
      return (failed "an instruction is truncated", Wire.bad)
    instructions := instructions.push ⟨(Wire.u8 b h).toNat, fieldBytes b o (o + accounts),
      fieldBytes b (o + accounts) (o + accounts + dataLen)⟩
    o := o + accounts + dataLen
  if o > b.size || o + 64 * signers > b.size then
    return (failed "the signatures are truncated", Wire.bad)
  let mut signatures : Array ByteArray := Array.emptyWithCapacity signers
  for i in [0:signers] do
    signatures := signatures.push (b.extract (o + 64 * i) (o + 64 * i + 64))
  let config := if mask == 0 then noSettings else
    let out := b.copySlice (at_ + 4) (ByteArray.emptyWithCapacity (4 + settings)) 0 4
    b.copySlice (keysAt + 32 * keyCount) out 4 settings
  return (⟨signatures, ⟨false, signers, (Wire.u8 b (at_ + 2)).toNat, (Wire.u8 b (at_ + 3)).toNat, keys,
    b.extract (at_ + 8) (at_ + 40), instructions, noLookups, true, config⟩, b.extract at_ o, ""⟩,
    o + 64 * signers)

/-- Parses the transaction that starts at offset `at_` of `b`. Returns it and the offset just past it
(`Wire.bad` if it is malformed). Every length comes from the input and is checked against it. -/
def parseAt (b : ByteArray) (at_ : Nat) : Transaction × Nat := Id.run do
  if Wire.u8 b at_ == 0x81 then
    return parseV1 b at_
  let count := Wire.varint b at_
  let first := Wire.skipVarint b at_
  if count == 0 || first > b.size || count.toNat > (b.size - first) / 64 then
    return (failed "the signatures are truncated", Wire.bad)
  let mut o := first + 64 * count.toNat
  let mut signatures : Array ByteArray := Array.emptyWithCapacity count.toNat
  for i in [0:count.toNat] do
    signatures := signatures.push (b.extract (first + 64 * i) (first + 64 * i + 64))
  let start := o
  let mut versioned := false
  if Wire.u8 b o >= 0x80 then
    if Wire.u8 b o != 0x80 then
      return (failed "unknown message version", Wire.bad)
    versioned := true
    o := o + 1
  if !(Wire.ok (Wire.adv b o 3)) then
    return (failed "the message header is truncated", Wire.bad)
  let signers := (Wire.u8 b o).toNat
  let readonlySigned := (Wire.u8 b (o + 1)).toNat
  let readonlyUnsigned := (Wire.u8 b (o + 2)).toNat
  o := o + 3
  let keyCount := Wire.varint b o
  let keysAt := Wire.skipVarint b o
  -- the keys, then the blockhash
  if keysAt > b.size || keyCount.toNat >= (b.size - keysAt) / 32 then
    return (failed "the account keys are truncated", Wire.bad)
  o := keysAt + 32 * keyCount.toNat + 32
  let mut keys : Array ByteArray := Array.emptyWithCapacity keyCount.toNat
  for i in [0:keyCount.toNat] do
    keys := keys.push (b.extract (keysAt + 32 * i) (keysAt + 32 * i + 32))
  let blockhash := b.extract (o - 32) o
  let ixCount := Wire.varint b o
  o := Wire.skipVarint b o
  if !(Wire.ok o) || ixCount > b.size.toUInt64 then
    return (failed "the instructions are truncated", Wire.bad)
  let mut instructions : Array Compiled := Array.emptyWithCapacity ixCount.toNat
  for _ in [0:ixCount.toNat] do
    let program := (Wire.u8 b o).toNat
    let accountsLen := Wire.adv b o 1
    let accounts := Wire.skipVarint b accountsLen
    let dataLen := Wire.skipN b accounts (Wire.varint b accountsLen) 1
    let data := Wire.skipVarint b dataLen
    let next := Wire.skipN b data (Wire.varint b dataLen) 1
    if !(Wire.ok next) then
      return (failed "an instruction is truncated", Wire.bad)
    instructions := instructions.push ⟨program, fieldBytes b accounts dataLen, fieldBytes b data next⟩
    o := next
  let mut lookups := noLookups
  if versioned then
    let tableCount := Wire.varint b o
    o := Wire.skipVarint b o
    if !(Wire.ok o) || tableCount > b.size.toUInt64 then
      return (failed "the address table lookups are truncated", Wire.bad)
    -- Each table needs its key and two length prefixes, even if both lists are empty.
    if tableCount.toNat > (b.size - o) / 34 then
      return (failed "an address table lookup is truncated", Wire.bad)
    if tableCount != 0 then
      lookups := Array.emptyWithCapacity tableCount.toNat
    for _ in [0:tableCount.toNat] do
      let writableLen := Wire.adv b o 32
      let writable := Wire.skipVarint b writableLen
      let readonlyLen := Wire.skipN b writable (Wire.varint b writableLen) 1
      let readonly := Wire.skipVarint b readonlyLen
      let next := Wire.skipN b readonly (Wire.varint b readonlyLen) 1
      if !(Wire.ok next) then
        return (failed "an address table lookup is truncated", Wire.bad)
      lookups := lookups.push ⟨b.extract o writableLen, fieldBytes b writable readonlyLen, fieldBytes b readonly next⟩
      o := next
  return (⟨signatures, ⟨versioned, signers, readonlySigned, readonlyUnsigned, keys, blockhash, instructions, lookups, false,
    noBytes⟩, b.extract start o, ""⟩, o)

/-- Parses a serialized transaction, which must be all of `b`. -/
def parse (b : ByteArray) : Transaction :=
  let (tx, stop) := parseAt b 0
  if tx.error != "" then tx
  else if stop != b.size then failed "bytes are left over after the message"
  else tx


end Tx
