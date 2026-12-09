import Solana.Bank
import Solana.SlotTime
import Solana.Table

/-!
# What a leader may put in its block

A leader must make its block valid. Every rule here is one that, broken by a single transaction, makes
Agave's validators reject the whole block (Agave v4.4.1, under Alpenglow). Two of them replay checks of
every block another leader made, by Agave's exact rules, before it is voted on (the end of this file): a
transaction processed before, and the block's cost limits.

* each transaction alone (`admissible`): its size, an encoding with nothing non-canonical or left over,
  the counts of signatures, keys, instructions and their accounts, and every signature valid;
* against the chain, as it is executed (in `RunReplay.step`): a recent blockhash or a durable nonce, not
  processed before on the chain (`key`, kept for the last 151 blocks), and a fee it can pay (only
  transactions `Bank.process` charges go in);
* the block's limits (`Costs`): 50,000,000 units in all, 20,000,000 on any account written, 50,000,000
  bytes of accounts created; a transaction goes in only if its cost as estimated before it runs fits
  (`cost`, from its limits; never under Agave's), and then counts its actual cost;
* which go first is the leader's choice: the most fee for the block they take (`priority`), as Agave's.
-/

namespace Leader

def blockUnits : UInt64 := 50000000
def accountUnits : UInt64 := 20000000
def allocatedMost : UInt64 := 50000000
/-- the bytes of entries in one block (Agave's own budget, which keeps it well within its shreds) -/
def entryBytesMost : UInt64 := 10485760

/-- The last slot this node led, from its record (`STATE/replay/led.bin`: the slot, 8 bytes, on disk before
the slot's first shred goes), as `Sys.readFileOrWhy` read it (asked for 9 bytes): `why` is why it could not
be read (0 if it was), `file` its bytes. Only no file at all (ENOENT, 2) means no slot was led: 0. Anything
else is an error, never 0, as a node that does not know the last slot it led could lead it again, two
blocks for one slot: a file that cannot be read (a directory, no permission, an I/O error), or one that is
not 8 bytes long. Returns what is wrong ("" if nothing) and the slot. -/
def ledOf (why : UInt64) (file : ByteArray) : String × UInt64 :=
  if why == 2 then ("", 0)
  else if why != 0 then (s!"cannot be read (errno {why})", 0)
  else if file.size != 8 then (s!"holds {if file.size > 8 then "more than 8" else toString file.size} bytes, not the 8 of a slot", 0)
  else ("", Wire.u64 file 0)

/-- A transaction that may go in a block as far as its own bytes say: the size its kind allows, encoded
exactly as it would be written back (no long forms of a length, nothing after it), 1 to 12 signatures,
one per signer and all valid, the header consistent, at most 64 instructions of at most 255 accounts
each, each run by a program among its own keys (not the payer), every account index in range, and at
most 64 accounts in all, a table it borrows from giving at least one. -/
def admissible (b : ByteArray) : Bool := Id.run do
  let (tx, used) := Tx.parseAt b 0
  let m := tx.message
  if tx.error != "" || used != b.size || b.size > (if m.v1 then 4096 else 1232) || tx.serialize != b
      || (!m.v1 && m.serialize != tx.signed) then
    return false
  if m.signers == 0 || m.signers > 12 || m.readonlySigned >= m.signers || m.keys.size < m.signers
      || m.readonlyUnsigned > m.keys.size - m.signers || m.instructions.size > 64 then
    return false
  let mut total : UInt64 := m.keys.size.toUInt64
  for l in m.lookups do
    if l.writable.size == 0 && l.readonly.size == 0 then
      return false
    total := total + l.writable.size.toUInt64 + l.readonly.size.toUInt64
  if total > 64 then
    return false
  for ix in m.instructions do
    if ix.program == 0 || ix.program >= m.keys.size || ix.accounts.size > 255 then
      return false
    for a in ix.accounts do
      if a.toUInt64 >= total then
        return false
  for hi : i in [0:m.keys.size] do
    for hj : j in [i + 1:m.keys.size] do
      if m.keys[i] == m.keys[j] then
        return false
  return tx.verify

/-- What the status cache knows a transaction by: its message (8 bytes of its hash; two messages that
share them only cost the second its place). -/
def key (tx : Tx.Transaction) : UInt64 := Wire.u64 (Sha256.hash tx.signed) 0 ||| 1

/-- Bytes of accounts the system program's instructions in `tx` ask to create, as Agave's cost model
counts them (or more), at most 20 MiB. -/
def allocated (tx : Tx.Transaction) : UInt64 := Id.run do
  let m := tx.message
  let mut sum : UInt64 := 0
  for ix in m.instructions do
    let program := if h : ix.program < m.keys.size then m.keys[ix.program] else ByteArray.empty
    if program == Sbpf.systemProgram then
      let tag := Wire.u32 ix.data 0
      let seed := if ix.data.size >= 44 then Wire.u64 ix.data 36 else 0
      let space := if tag == 0 || tag == 13 then Wire.u64 ix.data 12
        else if tag == 8 then Wire.u64 ix.data 4
        else if tag == 3 then (if seed < 1232 then Wire.u64 ix.data (52 + seed.toNat) else 10485760)
        else if tag == 9 then (if seed < 1232 then Wire.u64 ix.data (44 + seed.toNat) else 10485760)
        else 0
      sum := sum + min space 10485760
  return min sum 20971520

/-- A transaction's cost, running `units` and loading `loaded` bytes of accounts: its signatures (the
precompiles' too), the accounts it would write, its instructions' data, its units, and those bytes (a
page of 32 KiB at least). Estimated before it runs with its unit limit and `loadedLimit`; actual after. -/
def cost (tx : Tx.Transaction) (units loaded : UInt64) : UInt64 := Id.run do
  let m := tx.message
  let mut signatures : UInt64 := 720 * m.signers.toUInt64
  let mut data : UInt64 := 0
  for ix in m.instructions do
    let program := if h : ix.program < m.keys.size then m.keys[ix.program] else ByteArray.empty
    let count := Wire.u8 ix.data 0
    if program == Bank.ed25519Program then
      signatures := signatures + 2400 * count
    else if program == Bank.secp256k1Program then
      signatures := signatures + 6690 * count
    else if program == Bank.secp256r1Program then
      signatures := signatures + 4800 * count
    data := data + ix.data.size.toUInt64
  let mut writes := (m.keys.size - m.readonlySigned - m.readonlyUnsigned).toUInt64
  for l in m.lookups do
    writes := writes + l.writable.size.toUInt64
  return signatures + 300 * writes + (min data 65535) / 4 + units + max 8 ((loaded + 32767) / 32768 * 8)

/-- What a leader gains from a transaction for each unit of the block it takes, as Agave's scheduler ranks
them: the fee it keeps (the priority fee, and half the fee per signature; the other half is burned), in
millionths of a lamport per unit of the transaction's cost as estimated before it runs. The sum and the
product saturate, as Agave's (`calculate_priority_and_cost`, core/src/transaction_priority.rs:32-65), so a
higher fee never ranks lower. -/
def priority (tx : Tx.Transaction) : UInt64 :=
  let b := Bank.budget tx.message tx.message.keys
  let kept := if b.priority > 0xFFFFFFFFFFFFFFFF - 2500 * b.signatures then 0xFFFFFFFFFFFFFFFF
    else b.priority + 2500 * b.signatures
  if b.error != "" then 0
  else (if kept > 0xFFFFFFFFFFFFFFFF / 1000000 then 0xFFFFFFFFFFFFFFFF else kept * 1000000) / (cost tx b.limit b.loadedLimit + 1)

/-- The positions of `keys` from the highest key to the lowest, equal ones in the order given (a merge sort,
bottom up). -/
def order (keys : Array UInt64) : Array Nat := Id.run do
  let n := keys.size.toUInt64
  let mut a : Array Nat := Array.emptyWithCapacity keys.size
  for i in [0:keys.size] do
    a := a.push i
  let mut width : UInt64 := 1
  while width < n do
    let mut b : Array Nat := Array.emptyWithCapacity keys.size
    let mut lo : UInt64 := 0
    while lo < n do
      let mid := min (lo + width) n
      let hi := min (lo + 2 * width) n
      let mut i := lo
      let mut j := mid
      while i < mid || j < hi do
        let x := if h : i.toNat < a.size then a[i.toNat] else 0
        let y := if h : j.toNat < a.size then a[j.toNat] else 0
        let kx := if h : x < keys.size then keys[x] else 0
        let ky := if h : y < keys.size then keys[y] else 0
        if j >= hi || (i < mid && kx >= ky) then
          b := b.push x
          i := i + 1
        else
          b := b.push y
          j := j + 1
      lo := hi
    a := b
    width := 2 * width
  return a

/-- The costs of a block so far: in all, of the accounts created, and on each account written (the
first eight bytes of its key, which can only make an account's count higher than it is). -/
structure Costs where
  total : UInt64
  allocated : UInt64
  accounts : Array UInt64
  units : Array UInt64
  deriving Inhabited

def Costs.empty : Costs := ⟨0, 0, Array.emptyWithCapacity 1024, Array.emptyWithCapacity 1024⟩

/-- The accounts `tx` may write, as the first eight bytes of their keys: as its header says, before
reserved accounts are made read-only (so possibly more than Agave counts). `keys` are its keys with
those borrowed from tables after them, the writable ones first. -/
def writable (tx : Tx.Transaction) (keys : Array ByteArray) : Array UInt64 := Id.run do
  let m := tx.message
  let mut borrowed : UInt64 := 0
  for l in m.lookups do
    borrowed := borrowed + l.writable.size.toUInt64
  let mut out : Array UInt64 := Array.emptyWithCapacity 16
  for hk : k in [0:keys.size] do
    if (k < m.signers - m.readonlySigned) || (k >= m.signers && k < m.keys.size - m.readonlyUnsigned)
        || (k >= m.keys.size && (k - m.keys.size).toUInt64 < borrowed) then
      out := out.push (Wire.u64 keys[k] 0)
  return out

/-- The accounts `tx` locks for writing, as Agave's cost tracker charges them: `writable`, less the reserved
accounts and (unless the upgradeable loader is among its keys) the programs it invokes, as `Bank.process`
makes them read-only. -/
def writableLocked (tx : Tx.Transaction) (keys : Array ByteArray) : Array UInt64 := Id.run do
  let m := tx.message
  let mut borrowed : UInt64 := 0
  for l in m.lookups do
    borrowed := borrowed + l.writable.size.toUInt64
  let mut loaderPresent := false
  for key in keys do
    if key == Sbpf.loaderId then loaderPresent := true
  let mut out : Array UInt64 := Array.emptyWithCapacity 16
  for hk : k in [0:keys.size] do
    let key := keys[k]
    let mut invoked := false
    if !loaderPresent then
      for ix in m.instructions do
        if ix.program == k then invoked := true
    if ((k < m.signers - m.readonlySigned) || (k >= m.signers && k < m.keys.size - m.readonlyUnsigned)
        || (k >= m.keys.size && (k - m.keys.size).toUInt64 < borrowed)) && !invoked && !(Bank.reserved key) then
      out := out.push (Wire.u64 key 0)
  return out

/-- Bytes of accounts the system program's instructions in `tx` ask to create, exactly as Agave's cost model
counts them: each such instruction's space, at most 20 MiB in all; nothing at all if one of them does not
decode (too short for its kind, an unknown kind) or asks for more than 10 MiB. -/
def allocatedExact (tx : Tx.Transaction) : UInt64 := Id.run do
  let m := tx.message
  let mut sum : UInt64 := 0
  for ix in m.instructions do
    let program := if h : ix.program < m.keys.size then m.keys[ix.program] else ByteArray.empty
    if program == Sbpf.systemProgram then
      let d := ix.data
      let size := d.size.toUInt64
      let tag := Wire.u32 d 0
      let seed := Wire.u64 d 36
      -- the bytes each kind needs (with a seed, the seed's own), and where its space is (0: it has none)
      let (need, at_) : UInt64 × UInt64 :=
        if size < 4 then (4, 0)
        else if tag == 0 || tag == 13 then (52, 12)
        else if tag == 1 || tag == 6 || tag == 7 then (36, 0)
        else if tag == 2 || tag == 5 then (12, 0)
        else if tag == 4 || tag == 12 then (4, 0)
        else if tag == 8 then (12, 4)
        else if tag == 3 then (if seed > 1232 then 0xFFFFFFFFFFFFFFFF else 92 + seed, 52 + seed)
        else if tag == 9 then (if seed > 1232 then 0xFFFFFFFFFFFFFFFF else 84 + seed, 44 + seed)
        else if tag == 10 then (if seed > 1232 then 0xFFFFFFFFFFFFFFFF else 76 + seed, 0)
        else if tag == 11 then (if Wire.u64 d 12 > 1232 then 0xFFFFFFFFFFFFFFFF else 52 + Wire.u64 d 12, 0)
        else (0xFFFFFFFFFFFFFFFF, 0)
      if need > size then
        return 0
      if at_ != 0 then
        let space := Wire.u64 d at_.toNat
        if space > 10485760 then
          return 0
        sum := sum + space
  return min sum 20971520

/-- Whether `cost` more, `allocated` more and `cost` on each of `accounts` fit in the block's limits. -/
def Costs.fits (c : Costs) (cost allocated : UInt64) (accounts : Array UInt64) : Bool := Id.run do
  if c.total + cost > blockUnits || cost > accountUnits || c.allocated + allocated > allocatedMost then
    return false
  for a in accounts do
    for hk : k in [0:c.accounts.size] do
      if c.accounts[k] == a && (if h : k < c.units.size then c.units[k] else 0) + cost > accountUnits then
        return false
  return true

/-- The costs with `cost`, `allocated` and `cost` on each of `accounts` added. -/
def Costs.add (c0 : Costs) (cost allocated : UInt64) (accounts : Array UInt64) : Costs := Id.run do
  let mut c := { c0 with total := c0.total + cost, allocated := c0.allocated + allocated }
  for a in accounts do
    let mut found := false
    for k in [0:c.accounts.size] do
      if (if h : k < c.accounts.size then c.accounts[k] else 0) == a then
        if h : k < c.units.size then
          c := { c with units := c.units.set k (c.units[k] + cost) h }
          found := true
    if !found then
      c := { c with accounts := c.accounts.push a, units := c.units.push cost }
  return c

/-! The same costs with an index of their accounts (`--leader-index`): `fits` and `add` above look at every
account the block has written so far for each account a transaction writes, so a block's checks grow with
the square of its accounts (10,000 transfers to fresh accounts: some 200 million comparisons). `slots` is an
open-addressing table over the accounts' eight bytes (0: empty, else the position in `accounts` plus one),
at most half full, and the answers are the same. -/

/-- Where `slots` (a power of two in size) begins to look for `a`. -/
def slotFor (a : UInt64) (size : Nat) : UInt64 := ((a * 0x9E3779B97F4A7C15) >>> 32) % size.toUInt64

/-- The position of `a` in `c.accounts`, by `slots`, or `c.accounts.size`. -/
def Costs.at_ (c : Costs) (slots : Array UInt64) (a : UInt64) : Nat := Id.run do
  let first := slotFor a slots.size
  for hi : i in [0:slots.size] do
    let s := (slots[(first + i.toUInt64).toNat % slots.size]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi.upper))).toNat
    if s == 0 then
      return c.accounts.size
    if (if h : s - 1 < c.accounts.size then c.accounts[s - 1] == a else false) then
      return s - 1
  return c.accounts.size

/-- `slots` with `a` naming `position` (in the first empty place from where `a` begins). -/
def linkAt (slots : Array UInt64) (a : UInt64) (position : Nat) : Array UInt64 := Id.run do
  let first := slotFor a slots.size
  for hi : i in [0:slots.size] do
    let at_ := (first + i.toUInt64).toNat % slots.size
    have : at_ < slots.size := Nat.mod_lt _ (Nat.zero_lt_of_lt hi.upper)
    if slots[at_] == 0 then
      return slots.set at_ (position.toUInt64 + 1)
  return slots

/-- `Costs.fits`, by the index. -/
def Costs.fitsIn (c : Costs) (slots : Array UInt64) (cost allocated : UInt64) (accounts : Array UInt64) : Bool := Id.run do
  if c.total + cost > blockUnits || cost > accountUnits || c.allocated + allocated > allocatedMost then
    return false
  for a in accounts do
    let k := c.at_ slots a
    if k < c.accounts.size && (if h : k < c.units.size then c.units[k] else 0) + cost > accountUnits then
      return false
  return true

/-- `Costs.add`, keeping the index (doubled, from 1,024 places, whenever it would be over half full). -/
def Costs.addIn (c0 : Costs) (slots0 : Array UInt64) (cost allocated : UInt64) (accounts : Array UInt64) : Costs × Array UInt64 := Id.run do
  let mut c := { c0 with total := c0.total + cost, allocated := c0.allocated + allocated }
  let mut slots := slots0
  for a in accounts do
    let k := c.at_ slots a
    if h : k < c.units.size then
      if k < c.accounts.size then
        c := { c with units := c.units.set k (c.units[k] + cost) h }
        continue
    if 2 * (c.accounts.size + 1) > slots.size then
      let mut bigger : Array UInt64 := Array.replicate (max 1024 (2 * slots.size)) 0
      for hk : j in [0:c.accounts.size] do
        bigger := linkAt bigger c.accounts[j] j
      slots := bigger
    slots := linkAt slots a c.accounts.size
    c := { c with accounts := c.accounts.push a, units := c.units.push cost }
  return (c, slots)

-- ------------------------------------------------------------------ a block received, before it is voted on

/-! A block another leader made is dead to Agave if a single transaction in it was processed before, or if
its transactions together go over the block's cost limits; such a block is never voted on. What follows
is what replay (`RunReplay.step`) checks of every block it did not make itself, by Agave 4.3.2's rules:
`runtime/src/bank/check_transactions.rs` (the status cache), `runtime/src/transaction_execution.rs`
(`check_block_cost_limits`), `cost-model/src/cost_model.rs` and `cost_tracker.rs`, and
`runtime/src/slot_params.rs` (the limits). Unlike the leader's rules above, these are exact: a
leader may leave out what fits, a validator must not refuse what does. -/

/-- What the status cache knows a transaction by, in full: its message's hash (as Agave's `message_hash`, a
transaction is the same as another if its message is, whatever its signatures), as two words, the first
`key`. 127 bits: two messages that share them cannot be found. -/
def keys (tx : Tx.Transaction) : UInt64 × UInt64 :=
  let h := Sha256.hash tx.signed
  (Wire.u64 h 0 ||| 1, Wire.u64 h 8)

/-- Where among the first `upto` of `pairs` is `(a, b)` (`pairs.size` if nowhere). -/
def pairAt (pairs : Array (UInt64 × UInt64)) (a b : UInt64) (upto : Nat) : Nat := Id.run do
  for h : k in [0:min upto pairs.size] do
    have : k < pairs.size := Nat.lt_of_lt_of_le h.upper (Nat.min_le_right _ _)
    if pairs[k].1 == a && pairs[k].2 == b then
      return k
  return pairs.size

/-- Why a block's transactions (`pairs`, by `keys`) may not be processed, or "" if they may: one repeats
another of the block, or one was processed already in a block of `cache` (the status cache: of each of the
last 151 blocks on the chain, the transactions processed, two words each as `keys` gives them). Agave fails
such a transaction with AlreadyProcessed, and the block is dead. -/
def repeated (cache : Array (Array UInt64)) (pairs : Array (UInt64 × UInt64)) : String := Id.run do
  let mut size : UInt64 := 16
  while size < 2 * pairs.size.toUInt64 + 16 && size < 0x100000000 do
    size := 2 * size
  let mut seen := Set64.create size.toNat
  for h : t in [0:pairs.size] do
    let (a, b) := pairs[t]
    if seen.contains a then
      let u := pairAt pairs a b t
      if u < t then
        return s!"transaction {t} repeats transaction {u} of the block (AlreadyProcessed)"
    seen := seen.insert a
  for block in cache do
    for h : i in [0:block.size / 2] do
      let a := if hi : 2 * i < block.size then block[2 * i] else 0
      if seen.contains a then
        let b := if hi : 2 * i + 1 < block.size then block[2 * i + 1] else 0
        let t := pairAt pairs a b pairs.size
        if t < pairs.size then
          return s!"transaction {t} was processed already, in one of the last {cache.size} blocks (AlreadyProcessed)"
  return ""

/-- A block's limits (Agave's `CostTrackerLimits`): units in all, units on any account written, and bytes
of accounts created. -/
structure Limits where
  block : UInt64
  account : UInt64
  allocated : UInt64

/-- The limits of a block of a slot in `regime` (Agave's `SlotParams::cost_limits`): the legacy ones (24,000,000
units an account, 60,000,000 a block, 100,000,000 bytes) in the regime a run starts in (from slot 0); in one a
slot-time feature brought, those of its length (350 ms: 21,000,000, 52,500,000 and 87,500,000; 300 ms:
18,000,000, 45,000,000, 75,000,000; 250 ms: 15,000,000, 37,500,000, 62,500,000; 200 ms: 12,000,000,
30,000,000, 50,000,000). With `raise_block_limits_to_100m`, which is on, the units are 100/60 of those: on
mainnet now (200 ms) 20,000,000 an account and 50,000,000 a block. -/
def limitsAt (regime : SlotTime.Regime) : Limits :=
  let (account, block, allocated) : UInt64 × UInt64 × UInt64 :=
    if regime.from_ == 0 then (24000000, 60000000, 100000000)
    else if regime.ns == 350000000 then (21000000, 52500000, 87500000)
    else if regime.ns == 300000000 then (18000000, 45000000, 75000000)
    else if regime.ns == 250000000 then (15000000, 37500000, 62500000)
    else if regime.ns == 200000000 then (12000000, 30000000, 50000000)
    else (24000000, 60000000, 100000000)
  ⟨block * 100 / 60, account * 100 / 60, allocated⟩

/-- A transaction's cost once it has run (Agave's `calculate_cost_for_executed_transaction`), having run
`units` and loaded `loaded` bytes of accounts: 720 a signature of the message's, 2,400 for each ed25519
signature the precompile checks, 6,690 secp256k1, 4,800 secp256r1 (as the first byte of each of their
instructions counts them), 300 for each account the message asks to write (before any is made read-only),
a unit for every 4 bytes of the instructions' data, the units, and 8 for every 32 KiB page loaded. -/
def executedCost (tx : Tx.Transaction) (units loaded : UInt64) : UInt64 := Id.run do
  let m := tx.message
  let mut signatures : UInt64 := 720 * m.signers.toUInt64
  let mut data : UInt64 := 0
  for ix in m.instructions do
    let program := if h : ix.program < m.keys.size then m.keys[ix.program] else ByteArray.empty
    let count := Wire.u8 ix.data 0
    if program == Bank.ed25519Program then
      signatures := signatures + 2400 * count
    else if program == Bank.secp256k1Program then
      signatures := signatures + 6690 * count
    else if program == Bank.secp256r1Program then
      signatures := signatures + 4800 * count
    data := data + min ix.data.size.toUInt64 65535
  let mut writes := (m.keys.size - m.readonlySigned - m.readonlyUnsigned).toUInt64
  for l in m.lookups do
    writes := writes + l.writable.size.toUInt64
  return signatures + 300 * writes + (min data 65535) / 4 + units + (min loaded 0xFFFFFFFF + 32767) / 32768 * 8

/-- The bytes of accounts a system program instruction's `data` asks to create, as Agave's cost model reads it
(bincode, at most 1,232 bytes read, trailing bytes allowed): `some 0` for one that creates nothing, `none` for
one that cannot be read or asks for more than 10 MiB (then the transaction counts nothing at all). -/
def systemSpace (data : ByteArray) : Option UInt64 := Id.run do
  if data.size < 4 || data.size > 0x100000 then
    return none
  let tag := Wire.u32 data 0
  let size := data.size.toUInt64
  -- (a seed: its length at `at_`, then its bytes, which must be UTF-8)
  let seedAt : UInt64 := if tag == 11 then 12 else 36
  let seed := if seedAt + 8 <= size then Wire.u64 data seedAt.toNat else 0xFFFFFFFF
  let seedOk := seed <= 4096 && seedAt + 8 + seed <= size
    && Sbpf.utf8 (data.extract (seedAt + 8).toNat (seedAt + 8 + seed).toNat)
  let (need, spaceAt) : UInt64 × UInt64 :=
    if tag == 0 || tag == 13 then (52, 12)
    else if tag == 1 || tag == 6 || tag == 7 then (36, 0)
    else if tag == 2 || tag == 5 then (12, 0)
    else if tag == 4 || tag == 12 then (4, 0)
    else if tag == 8 then (12, 4)
    else if tag == 3 then (if seedOk then (92 + seed, 52 + seed) else (0xFFFFFFFF, 0))
    else if tag == 9 then (if seedOk then (84 + seed, 44 + seed) else (0xFFFFFFFF, 0))
    else if tag == 10 then (if seedOk then (76 + seed, 0) else (0xFFFFFFFF, 0))
    else if tag == 11 then (if seedOk then (52 + seed, 0) else (0xFFFFFFFF, 0))
    else (0xFFFFFFFF, 0)
  if need > size || need > 1232 then
    return none
  if spaceAt == 0 then
    return some 0
  let space := Wire.u64 data spaceAt.toNat
  return if space > 10485760 then none else some space

/-- Bytes of accounts the system program's instructions in `tx` ask to create, as Agave's cost model counts
them (`calculate_allocated_accounts_data_size`): their sum, at most 20 MiB; nothing if one of them cannot be
read or asks for more than 10 MiB. -/
def allocatedBy (tx : Tx.Transaction) : UInt64 := Id.run do
  let m := tx.message
  let mut sum : UInt64 := 0
  for ix in m.instructions do
    let program := if h : ix.program < m.keys.size then m.keys[ix.program] else ByteArray.empty
    if program == Sbpf.systemProgram then
      match systemSpace ix.data with
      | none => return 0
      | some space => sum := sum + space
  return min sum 20971520

/-- The accounts `tx` writes, as Agave's `is_writable` has them: of `keys` (its own, then those it takes from
address tables, the writable ones first), those the message asks to write, less the programs it calls (unless
it names the upgradeable loader) and the reserved addresses. -/
def writableKeys (tx : Tx.Transaction) (keys : Array ByteArray) : Array ByteArray := Id.run do
  let m := tx.message
  let mut borrowed : UInt64 := 0
  for l in m.lookups do
    borrowed := borrowed + l.writable.size.toUInt64
  let mut loader := false
  for key in keys do
    if key == Sbpf.loaderId then
      loader := true
  let mut out : Array ByteArray := Array.emptyWithCapacity 16
  for hk : k in [0:keys.size] do
    let asked := if k < m.signers then k < m.signers - m.readonlySigned
      else if k < m.keys.size then k < m.keys.size - m.readonlyUnsigned
      else (k - m.keys.size).toUInt64 < borrowed
    let mut called := false
    if !loader then
      for ix in m.instructions do
        if ix.program == k then
          called := true
    if asked && !called && !(Bank.reserved keys[k]) then
      out := out.push keys[k]
  return out

/-- What the transactions of a received block cost so far (Agave's `CostTracker`): in all, the bytes of accounts
created, and on each account written, by its whole address. -/
structure Tracker where
  total : UInt64
  allocated : UInt64
  accounts : Array ByteArray
  units : Array UInt64
  /-- finds an account's place in `accounts` (`Sbpf.keyAt`) -/
  slots : Array UInt64

def Tracker.empty : Tracker := ⟨0, 0, Array.emptyWithCapacity 1024, Array.emptyWithCapacity 1024, Array.replicate 4096 0⟩

/-- `Sbpf.keyLink` for the address about to be pushed (at `keys.size`), the table first doubled when the
addresses would fill half of it. (`slots` is read before it is taken: a parameter read after `t := slots`
keeps a second reference to the table until the function returns, and the link would then copy all of it.) -/
def keyLinkGrowing (slots : Array UInt64) (keys : Array ByteArray) (key : ByteArray) : Array UInt64 := Id.run do
  let size := slots.size
  let mut t := slots
  if 2 * (keys.size + 1) > size then
    t := Array.replicate (2 * size + 1024) 0
    for h : k in [0:keys.size] do
      t := Sbpf.keyLink t keys keys[k] k
  return Sbpf.keyLink t keys key keys.size

/-- A transaction processed, costing `cost`, creating `allocated` bytes of accounts and writing `writable`,
added as Agave's `CostTracker::try_add` adds it: the tracker after, and the limit it would go over ("" if
none: then it is added).

Every limit is checked first, the tracker only read (as Agave's `would_fit`, then `add_transaction_cost`);
the tracker is then taken apart and its arrays changed in place. (Changing them while `t0` was still kept,
to be returned should a later account go over, copied the arrays of addresses, costs and slots, and took a
reference to every address again, for each transaction: a block's cost grew with the square of its
accounts.) -/
def Tracker.add (t0 : Tracker) (l : Limits) (cost allocated : UInt64) (writable : Array ByteArray) : Tracker × String := Id.run do
  if t0.total + cost > l.block then
    return (t0, s!"its cost, {cost}, takes the block's to {t0.total + cost}, over {l.block} (WouldExceedMaxBlockCostLimit)")
  if cost > l.account then
    return (t0, s!"its cost, {cost}, is over the {l.account} an account may take (WouldExceedMaxAccountCostLimit)")
  if t0.allocated + allocated > l.allocated then
    return (t0, s!"it takes the bytes of accounts created to {t0.allocated + allocated}, over {l.allocated} (WouldExceedAccountDataBlockLimit)")
  -- each account written, in order: what it would cost with this transaction (what it cost before, and this
  -- cost once for each time the account came before it in `writable`, as adding them one by one gives)
  for h : i in [0:writable.size] do
    let key := writable[i]'h.upper
    let at_ := Sbpf.keyAt t0.slots t0.accounts key
    let mut now : UInt64 := if hu : at_ < t0.units.size then t0.units[at_] else 0
    for hj : j in [0:i] do
      if writable[j]'(Nat.lt_trans hj.upper h.upper) == key then
        now := now + cost
    now := now + cost
    if now > l.account then
      return (t0, s!"it takes the cost on account {Base58.encode key} to {now}, over {l.account} (WouldExceedMaxAccountCostLimit)")
  let ⟨total, allocatedBefore, accounts0, units0, slots0⟩ := t0
  let mut accounts := accounts0
  let mut units := units0
  let mut slots := slots0
  for key in writable do
    let at_ := Sbpf.keyAt slots accounts key
    if h : at_ < units.size then
      units := units.set at_ (units[at_] + cost) h
    else
      slots := keyLinkGrowing slots accounts key
      accounts := accounts.push key
      units := units.push cost
  return (⟨total + cost, allocatedBefore + allocated, accounts, units, slots⟩, "")

/-- The accounts a transaction may lock (Agave's `get_transaction_account_lock_limit`): 128 with
`increase_tx_account_lock_limit`, else 64. -/
def lockLimit (features : UInt64) : Nat :=
  if Features.has features Features.moreAccountLocks then 128 else 64

/-- Whether `error` is one that validating a transaction's fee payer gives (Agave's
`validate_transaction_fee_payer`): no such account, one that may not pay, too little to pay, or too little
left to stay rent-exempt. -/
def feePayerError (error : String) : Bool :=
  error == "AccountNotFound" || error == "InvalidAccountForFee" || error == "InsufficientFundsForFee"
    || error == "InsufficientFundsForRent { account_index: 0 }"

/-- What Agave's replay makes of a transaction of a received block, run as `Bank.process` ran it (`charged`,
`error`): it names `keys` accounts in all (its own, then those it takes from tables) and, if `known`, a recent
blockhash (else it is a durable nonce's). Returns why the block is dead because of it ("" if it is not), and
whether it is a no-op.
* More accounts than a transaction may lock: TooManyAccountLocks, checked of every transaction of an entry
  before any runs (`blockstore_processor.rs`, `validate_entry_transactions`).
* Charged (run, or only its fee taken): committed, whatever it did.
* Not charged, its fee payer unable to pay, it names a recent blockhash, and `relax_fee_payer_constraint` is on
  (SIMD-0290): a no-op, committed. It changes no account and pays nothing, but its signatures count, it goes in
  the status cache, and it costs as if it had run its whole compute-unit limit and loaded its whole data limit.
* Any other not charged (no such blockhash, a nonce that is not valid, a compute budget asked for wrongly, an
  account named twice, an address table that does not hold, processed before, ...): Agave cannot commit it,
  `execute_batch` fails with its error, and the block is dead. -/
def received (features : UInt64) (known : Bool) (keys : Nat) (charged : Bool) (error : String) : String × Bool :=
  if keys > lockLimit features then (s!"TooManyAccountLocks ({keys} accounts, at most {lockLimit features})", false)
  else if charged then ("", false)
  else if Features.has features Features.relaxFeePayer && known && feePayerError error then ("", true)
  else (s!"{if error == "" then "not processed" else error} (not committed, so the block is dead)", false)

end Leader
