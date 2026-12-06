import Parallel
import Solana.Block
import Crypto.Sha256
import Ipc
import Sys

/-! What a worker message costs the executor (`Parallel.Worker.request`, then `Parallel.sendTx`, which
writes the message into the worker's ring; the transaction as `Tx.Transaction.serialize` gives it): ns per
message and bytes per message, for the 183 transactions of `tests/blocks/mainnet-474319150.block`.

Their accounts are made up, in mainnet-like sizes, as `RunReplay.gather` lays them out: the address tables
first (56 bytes and 32 per address), then one for each address the transaction names or takes from a
table. A program it calls is an upgradeable program's account (36 bytes). Of the others, by their address:
30% are wallets (no data), 40% token accounts (165 bytes), 10% mints (82), 17.5% other state (200 to
1,000 bytes), 2% 1 to 10 KiB, 0.5% 10 to 100 KiB. Three cases: every account sent whole (`whole`);
every other one that is not a table held by the worker for the block, so sent by its address (`held`); and
only the first 4 accounts of each, sent whole (`small`; in its first round, untimed, the first is also
named as a program to register again).

Each message is also read back as the worker reads it (`Parallel.worker`, kind 3), and everything sent
and read is hashed into `digest`, which must be the same before and after a change.

    build/leanc -I rt -I lib -I client -o build/bench-send deploy/ec2/bench/send_message.lean
    taskset -c 3 build/bench-send [rounds] [only case 1, 2 or 3] -/

/-- A number for each address (its first 16 bytes mixed). -/
def mixOf (k : ByteArray) : UInt64 :=
  let x := (Wire.u64 k 0 ^^^ (Wire.u64 k 8 * 0x9E3779B97F4A7C15)) * 0xBF58476D1CE4E5B9
  x ^^^ (x >>> 31)

/-- `n` bytes made from `seed`. -/
def bytesOf (seed : UInt64) (n : Nat) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity (n + 8)
  let mut x := seed ||| 1
  while b.size < n do
    x := x ^^^ (x <<< 13)
    x := x ^^^ (x >>> 7)
    x := x ^^^ (x <<< 17)
    b := Wire.putU64 b x
  return b.extract 0 n

def ownerOf (n : UInt64) : ByteArray := bytesOf (n + 77) 32

/-- The made-up account at `key` (a program the transaction calls: `program`). -/
def accountFor (key : ByteArray) (program : Bool) : Sbpf.Account := Id.run do
  let h := mixOf key
  if program then
    let data := Wire.putU64 (Wire.putU64 (Wire.putU64 (Wire.putU64 (Fast.push32 ByteArray.empty 2) h) (h + 1)) (h + 2)) (h + 3)
    return ⟨key, Sbpf.loaderId, 1141440, data, true⟩
  let u := h % 1000
  let size : Nat :=
    if u < 300 then 0
    else if u < 700 then 165
    else if u < 800 then 82
    else if u < 975 then 200 + ((h >>> 20) % 801).toNat
    else if u < 995 then 1024 + ((h >>> 20) % 9217).toNat
    else 10240 + ((h >>> 20) % 92161).toNat
  return ⟨key, ownerOf (u % 7), 2039280 + u, bytesOf h size, false⟩

/-- A made-up address table at `key` with at least `n` addresses. -/
def tableFor (key : ByteArray) (n : Nat) : Sbpf.Account :=
  let h := mixOf key
  let count := min 256 (n + (h % 64).toNat)
  ⟨key, ownerOf 99, 1000000, bytesOf h 56 ++ bytesOf (h + 3) (32 * count), false⟩

/-- A transaction's accounts as `gather` lays them out, and how many come first as tables. -/
def accountsOf (tx : Tx.Transaction) : Array Sbpf.Account := Id.run do
  let msg := tx.message
  let mut accounts : Array Sbpf.Account := Array.emptyWithCapacity 64
  let mut keys := msg.keys
  let mut tables : Array Sbpf.Account := Array.emptyWithCapacity 4
  for l in msg.lookups do
    let mut most : Nat := 0
    for i in l.writable do
      most := max most (i.toNat + 1)
    for i in l.readonly do
      most := max most (i.toNat + 1)
    let t := tableFor l.table most
    tables := tables.push t
    accounts := accounts.push t
  for pass in [0:2] do
    for hl : j in [0:msg.lookups.size] do
      let l := msg.lookups[j]
      let table := if ht : j < tables.size then tables[j].data else ByteArray.empty
      for index in (if pass == 0 then l.writable else l.readonly) do
        let at_ := 56 + 32 * index.toNat
        if at_ + 32 <= table.size then
          keys := keys.push (table.extract at_ (at_ + 32))
  for hk : k in [0:keys.size] do
    let mut program := false
    for ix in msg.instructions do
      if ix.program == k then
        program := true
    accounts := accounts.push (accountFor keys[k] program)
  return accounts

/-- What the worker reads of a message of kind 3, put back together as bytes (as `Parallel.worker` reads it,
with every account given whole or by its address). -/
def readBack (b : ByteArray) : ByteArray := Id.run do
  let (raw, o1) := Parallel.bytesAt b 2
  let (blockhash, o2) := Parallel.bytesAt b o1
  let count := (Wire.u32 b o2.toNat).toNat
  let mut o := o2 + 4
  let mut out := (ByteArray.empty.push (Wire.u8 b 1).toUInt8) ++ raw ++ blockhash
  for _ in [0:count] do
    let by_ := Wire.u8 b o.toNat
    if by_ == 1 || by_ == 2 then
      out := (out.push by_.toUInt8) ++ b.extract (o + 1).toNat (o + 33).toNat
      o := o + 33
    else
      let (a, next) := Parallel.accountAt b (o + 1)
      o := next
      out := Parallel.putAccount (out.push 0) a
  let registers := (Wire.u32 b o.toNat).toNat
  for k in [0:registers] do
    out := out ++ b.extract (o + 4 + 32 * k.toUInt64).toNat (o + 36 + 32 * k.toUInt64).toNat
  return out

/-- `xs` in order. -/
def sorted (xs : Array UInt64) : Array UInt64 := Id.run do
  let mut out : Array UInt64 := Array.emptyWithCapacity xs.size
  for x in xs do
    let mut next : Array UInt64 := Array.emptyWithCapacity (out.size + 1)
    let mut put := false
    for y in out do
      if !put && x < y then
        next := next.push x
        put := true
      next := next.push y
    out := if put then next else next.push x
  return out

def median (xs : Array UInt64) : UInt64 :=
  let s := sorted xs
  if h : s.size / 2 < s.size then s[s.size / 2] else 0

def least (xs : Array UInt64) : UInt64 :=
  let s := sorted xs
  if h : 0 < s.size then s[0] else 0

/-- Command-line argument `i` as a number, or `default`. -/
def argNat (i : Nat) (default : Nat) : IO Nat := do
  if (← Sys.argc) <= i then
    return default
  let s := (← Sys.arg i).toUTF8
  let mut n := 0
  for c in s do
    if c >= 48 && c <= 57 then
      n := 10 * n + (c - 48).toNat
  return if n == 0 then default else n

def main : IO Unit := do
  let rounds ← argNat 1 300
  -- (only this case timed, 1 to 3: for counting instructions)
  let only ← argNat 2 0
  let file ← IO.FS.readBinFile "tests/blocks/mainnet-474319150.block"
  let block := Block.contents (Block.savedShreds file)
  let txs := block.transactions
  let mut accounts : Array (Array Sbpf.Account) := Array.emptyWithCapacity txs.size
  for tx in txs do
    accounts := accounts.push (accountsOf tx)
  let machine := Sbpf.Machine.create ⟨0, 0, 0, 0, 0⟩ 200000
  let ring ← Ipc.Ring.createLazy 256 (2 * 1048576) (← Ipc.Waiter.create)
  let mut digest := Sha256.hash ByteArray.empty
  for case_ in [0:3] do
    let name := if case_ == 0 then "whole" else if case_ == 1 then "held" else "small"
    let mut holdsOf : Array (Array Bool) := Array.emptyWithCapacity txs.size
    let mut accountsOf : Array (Array Sbpf.Account) := Array.emptyWithCapacity txs.size
    for hi : i in [0:txs.size] do
      let all := if h : i < accounts.size then accounts[i] else Array.emptyWithCapacity 0
      let mut mine : Array Sbpf.Account := Array.emptyWithCapacity all.size
      for a in all do
        if case_ != 2 || mine.size < 4 then
          mine := mine.push a
      accountsOf := accountsOf.push mine
      let tables := txs[i].message.lookups.size
      let mut holds : Array Bool := Array.emptyWithCapacity mine.size
      for k in [0:mine.size] do
        holds := holds.push (case_ == 1 && k >= tables && k % 2 == 1)
      holdsOf := holdsOf.push holds
    -- (a first round, as the block's first: the worker is sent what it will hold; then the rounds timed)
    let mut worker : Parallel.Worker := ⟨ring, ring, Array.emptyWithCapacity 0, Array.replicate 64 0,
      Array.emptyWithCapacity 64, Array.emptyWithCapacity 0, false, 0, Array.emptyWithCapacity 0⟩
    let mut perRound : Array UInt64 := Array.emptyWithCapacity rounds
    let mut popRound : Array UInt64 := Array.emptyWithCapacity rounds
    let mut bytes : Nat := 0
    let mut sent : Nat := 0
    for r in [0:(if only == 0 || only == case_ + 1 then rounds + 1 else 2)] do
      -- (a round is a block: the programs registered again in the last are not kept)
      worker := { worker with programs := Array.emptyWithCapacity 0, index := Array.replicate 64 0 }
      let t0 ← Sys.nowUs
      for hi : i in [0:txs.size] do
        let tx := txs[i]
        let mine := if h : i < accountsOf.size then accountsOf[i] else Array.emptyWithCapacity 0
        let holds := if h : i < holdsOf.size then holdsOf[i] else Array.emptyWithCapacity 0
        -- (in the small case, in the first round, untimed, its first account's address also goes as a program
        -- to register again)
        let register : Array ByteArray := if case_ == 2 && r == 0 then (if h : 0 < mine.size then #[mine[0].key] else #[]) else #[]
        let (w2, out, how, drop) := worker.request machine mine mine.size register holds 0 0
        if !(← Parallel.sendTx ring worker.forget tx.serialize tx.message.blockhash out how register drop) then
          IO.println "the ring is full"
          return
        worker := w2
      let t1 ← Sys.nowUs
      -- the worker's side: each taken out of the ring, and read
      for _ in [0:txs.size] do
        match ← ring.pop with
        | none => IO.println "a message is missing"
        | some m =>
          if r == 1 then
            bytes := bytes + m.data.size
            sent := sent + 1
          if r <= 1 then
            digest := Sha256.hash (digest ++ Sha256.hash m.data ++ Sha256.hash (readBack m.data))
      let t2 ← Sys.nowUs
      if r >= 1 then
        perRound := perRound.push (t1 - t0)
        popRound := popRound.push (t2 - t1)
    let n := txs.size.toUInt64
    IO.println s!"{name}: {txs.size} messages, {bytes / sent} bytes each on average; request+push median {1000 * median perRound / n} ns/message (min {1000 * least perRound / n}), pop+read {1000 * median popRound / n} ns/message"
  IO.println s!"digest {Base58.encode digest}"
