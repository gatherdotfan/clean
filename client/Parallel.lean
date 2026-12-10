import Ipc
import Encoding.Json
import Solana.Bank
import Solana.Verified
import Solana.WarmCode
import Crypto.Blake3Native
import Alloc

/-!
# Executing a block's transactions on several cores

Most of a block's time goes into running its transactions' programs. With `--workers N` the executor
forks N processes at its start, before it holds the state, and sends each transaction to one of them as
soon as every earlier transaction it depends on has been kept: one that wrote an account it uses, or
read an account it writes (`plan`). Its accounts go with it, read as that leaves them; the worker runs it
(`Bank.process`) and sends back what changed, and the executor keeps the changes in the block's order. So
the accounts change as they would one transaction after another, and the bank hash is the same.

A transaction may also go to a worker before what it waits for is kept, when all of that went to the same
worker before it (`follows`): the worker runs them in turn, and holds every account it was sent or changed
in the block as it left it. The executor notes which workers hold each account as the last transaction
sent that may change it leaves it, and sends such an account by its address alone.

A worker keeps the programs it has registered, as the executor would. A program's code (its program data
account) goes to a worker once for each version of it (the slot it was deployed at, and its size), and
a program of the first two loaders (whose account is its code, and never changes) once at all. When a
transaction kept changes a program, the executor registers it again, and each worker is sent it again;
a worker that held it, or ran the transaction (and registered it again itself), is told to forget what it
held of it first (`Worker.dropFirst`). What a worker holds of the upgradeable loader's programs is bounded (`--program-cache`, `Worker.request`):
beyond it, the executor tells it to forget those it was sent a transaction for least lately, and sends
their code again when one is next called there. That costs only reading and verifying it again.

At the end of a block the workers also hash the accounts it changed, each a share of them, for the
lattice hash (`hashes`).
-/

namespace Parallel

/-- A worker as the executor sees it: where its requests go and its answers come from, the programs it
has registered (address, then from when each is callable and the size of its code, then the slot of the last
block a transaction that calls it was sent to it in: `versionOf`, then `stampAt`) and where each is
(`index`, open-addressed, each a position plus one), the program accounts of the first two loaders it
holds, the transactions it has in hand (in the order sent), whether it is to forget its programs before
the next (a program changed since it was last sent one), its process (a child of the executor's; 0 if
not known), and the programs it is to forget with its next transaction, whatever it holds of them (one of
the upgradeable loader changed since it was registered there: `Worker.request`). -/
structure Worker where
  ask : Ipc.Ring
  hear : Ipc.Ring
  programs : Array ByteArray
  index : Array Nat
  held : Array ByteArray
  queue : Array Nat
  forget : Bool
  pid : UInt64
  dropFirst : Array ByteArray
  deriving Inhabited

/-- Where a transaction went: not sent yet (`idle`), run by the executor itself (`here`), kept (`kept`), or the
worker it went to. -/
def idle : Nat := 0xFFFFFFFF
def kept : Nat := 0xFFFFFFFE
def here : Nat := 0xFFFFFFFD

/-- The most transactions a worker has in hand. -/
def depth : Nat := 3

/-- The largest message: a transaction, and accounts up to its 64 MiB of loaded data and some. -/
def messageMost : UInt64 := 96 * 1048576

def same (a b : Sbpf.Account) : Bool :=
  a.lamports == b.lamports && a.executable == b.executable && a.owner == b.owner && a.data == b.data

/-- An account that does not exist (as the executor holds one). -/
def absent (key : ByteArray) : Sbpf.Account := ⟨key, Sbpf.systemProgram, 0, ByteArray.empty, false⟩

def putBytes (b data : ByteArray) : ByteArray := Fast.push32 b data.size.toUInt64 ++ data

def putAccount (b : ByteArray) (a : Sbpf.Account) : ByteArray :=
  putBytes ((Wire.putU64 (b ++ a.key ++ a.owner) a.lamports).push (if a.executable then 1 else 0)) a.data

/-- The account written at `o` by `putAccount`, and where the next begins. -/
def accountAt (b : ByteArray) (o : UInt64) : Sbpf.Account × UInt64 :=
  let len := Wire.u32 b (o + 73).toNat
  (⟨b.extract o.toNat (o + 32).toNat, b.extract (o + 32).toNat (o + 64).toNat, Wire.u64 b (o + 64).toNat,
    b.extract (o + 77).toNat (o + 77 + len).toNat, Wire.u8 b (o + 72).toNat == 1⟩, o + 77 + len)

def bytesAt (b : ByteArray) (o : UInt64) : ByteArray × UInt64 :=
  let len := Wire.u32 b o.toNat
  (b.extract (o + 4).toNat (o + 4 + len).toNat, o + 4 + len)

/-- What a worker must know of the block: the machine's clock, latest blockhash, fee, features, whether to
interpret and to run p-token natively, the sysvars, and the stakes (message 1). -/
def blockMessage (m : Sbpf.Machine) : ByteArray := Id.run do
  let c := m.clock
  let mut b := Wire.putU64 (Wire.putU64 (Wire.putU64 (Wire.putU64 (Wire.putU64 (ByteArray.empty.push 1) c.slot) c.epochStartTimestamp)
    c.epoch) c.leaderScheduleEpoch) c.unixTimestamp
  b := Wire.putU64 (Wire.putU64 (putBytes b m.blockhash) m.lamportsPerSignature) m.features
  -- (bit 0: interpret; bits 1-2: `tokenNative`)
  b := b.push ((if m.interpret then (1 : UInt8) else 0) ||| ((m.tokenNative.toUInt8 &&& 3) <<< 1))
  let s := m.sysvars
  b := putBytes (putBytes (putBytes (putBytes (putBytes b s.rent) s.epochSchedule) s.epochRewards) s.slotHashes) s.stakeHistory
  return putBytes (Wire.putU64 b s.lastRestartSlot) m.stakes

/-- The machine `m` with the block of message `b` set in it. -/
def withBlock (m : Sbpf.Machine) (b : ByteArray) : Sbpf.Machine := Id.run do
  let clock : Sbpf.Clock := ⟨Wire.u64 b 1, Wire.u64 b 9, Wire.u64 b 17, Wire.u64 b 25, Wire.u64 b 33⟩
  let (blockhash, o1) := bytesAt b 41
  let fee := Wire.u64 b o1.toNat
  let features := Wire.u64 b (o1 + 8).toNat
  let interpret := Wire.u8 b (o1 + 16).toNat &&& 1 == 1
  let tokenNative := (Wire.u8 b (o1 + 16).toNat >>> 1) &&& 3
  let (rent, o2) := bytesAt b (o1 + 17)
  let (schedule, o3) := bytesAt b o2
  let (rewards, o4) := bytesAt b o3
  let (hashes, o5) := bytesAt b o4
  let (history, o6) := bytesAt b o5
  let restart := Wire.u64 b o6.toNat
  let (stakes, _) := bytesAt b (o6 + 8)
  return { m with
    clock := clock, blockhash := blockhash, lamportsPerSignature := fee, features := features, interpret := interpret, tokenNative := tokenNative,
    sysvars := ⟨rent, schedule, rewards, hashes, history, restart, 0⟩, stakes := stakes }

/-- A transaction for a worker (message 3): whether to forget its programs first, the transaction as sent,
the blockhash it is checked against, its accounts (each whole, or by its address alone: 1, a program of the
first two loaders the worker holds; 2, an account it holds for the block), the programs to register
again from their code among them, and the programs to forget before (`Worker.request`). -/
def txMessage (forget : Bool) (tx blockhash : ByteArray) (accounts : Array Sbpf.Account) (how : ByteArray) (register : Array ByteArray)
    (drop : Array ByteArray) : ByteArray := Id.run do
  let mut b := putBytes (putBytes ((ByteArray.empty.push 3).push (if forget then 1 else 0)) tx) blockhash
  b := Fast.push32 b accounts.size.toUInt64
  for h : k in [0:accounts.size] do
    let a := accounts[k]
    let by_ := if hb : k < how.size then how[k] else 0
    if by_ != 0 then
      b := (b.push by_) ++ a.key
    else
      b := putAccount (b.push 0) a
  b := Fast.push32 b register.size.toUInt64
  for key in register do
    b := b ++ key
  b := Fast.push32 b drop.size.toUInt64
  for key in drop do
    b := b ++ key
  return b

/-- Programs for a worker to register before the first block (message 5, `--warm-programs`): their accounts,
each whole (each program account of the upgradeable loader, and the account of its code), and the programs.
It answers with a message 5 once they are registered. -/
def registerMessage (accounts : Array Sbpf.Account) (register : Array ByteArray) : ByteArray := Id.run do
  let mut b := Fast.push32 (ByteArray.empty.push 5) accounts.size.toUInt64
  for a in accounts do
    b := putAccount b a
  b := Fast.push32 b register.size.toUInt64
  for key in register do
    b := b ++ key
  return b

/-- Copies `b` to address `p`, and gives the address after it. -/
def putAt (p : UInt64) (b : ByteArray) : IO UInt64 := do
  Mem.move p (Unsafe.addr b + 24) b.size.toUInt64
  return p + b.size.toUInt64

/-- Sends `txMessage forget tx blockhash accounts how register drop` on ring `r`, written straight into its slot
(no copy of it is made first), and gives its bytes. 0 if the ring is full, or if the message would come to
`messageMost` less 64 bytes or more. -/
def sendTxSized (r : Ipc.Ring) (forget : Bool) (tx blockhash : ByteArray) (accounts : Array Sbpf.Account) (how : ByteArray)
    (register drop : Array ByteArray) : IO UInt64 := do
  -- (its size first, as `txMessage` writes it)
  let mut size : UInt64 := 22 + tx.size.toUInt64 + blockhash.size.toUInt64
  for h : k in [0:accounts.size] do
    let a := accounts[k]
    let by_ := if hb : k < how.size then how[k] else 0
    size := size + 1 + a.key.size.toUInt64 + (if by_ != 0 then 0 else a.owner.size.toUInt64 + 13 + a.data.size.toUInt64)
  for key in register do
    size := size + key.size.toUInt64
  for key in drop do
    size := size + key.size.toUInt64
  if size + 64 >= messageMost then
    return 0
  let start ← r.claim size
  if start == 0 then
    return 0
  Mem.store8 start 3
  Mem.store8 (start + 1) (if forget then 1 else 0)
  Mem.store32 (start + 2) tx.size.toUInt64
  let mut p ← putAt (start + 6) tx
  Mem.store32 p blockhash.size.toUInt64
  p ← putAt (p + 4) blockhash
  Mem.store32 p accounts.size.toUInt64
  p := p + 4
  for h : k in [0:accounts.size] do
    let a := accounts[k]
    let by_ := if hb : k < how.size then how[k] else 0
    Mem.store8 p by_.toUInt64
    p ← putAt (p + 1) a.key
    if by_ == 0 then
      p ← putAt p a.owner
      Mem.store64 p a.lamports
      Mem.store8 (p + 8) (if a.executable then 1 else 0)
      Mem.store32 (p + 9) a.data.size.toUInt64
      p ← putAt (p + 13) a.data
  Mem.store32 p register.size.toUInt64
  p := p + 4
  for key in register do
    p ← putAt p key
  Mem.store32 p drop.size.toUInt64
  p := p + 4
  for key in drop do
    p ← putAt p key
  r.publish 0 size
  return size

/-- `sendTxSized`: whether it was sent. -/
def sendTx (r : Ipc.Ring) (forget : Bool) (tx blockhash : ByteArray) (accounts : Array Sbpf.Account) (how : ByteArray)
    (register drop : Array ByteArray) : IO Bool := do
  return (← sendTxSized r forget tx blockhash accounts how register drop) != 0

/-- The version of the program registered at `key` in `m` (its address, from when it is callable, and the size
of its code), or empty if none is. -/
def versionOf (m : Sbpf.Machine) (key : ByteArray) : ByteArray :=
  let at_ := m.find key
  if h : at_ < m.programs.size then Wire.putU64 (Wire.putU64 (ByteArray.emptyWithCapacity 48 ++ key) m.programs[at_].since) m.programs[at_].holderSize.toUInt64
  else ByteArray.empty

/-- The open-addressed `index` of `programs`, by the first eight bytes of each address. -/
def indexOf (programs : Array ByteArray) : Array Nat := Id.run do
  let mut size : UInt64 := 64
  while size < 2 * programs.size.toUInt64 do
    size := 2 * size
  let mut index : Array Nat := Array.replicate size.toNat 0
  for hk : k in [0:programs.size] do
    let mut i := (Wire.u64 programs[k] 0 * (0x9E3779B97F4A7C15 : UInt64) >>> 20).toNat &&& (index.size - 1)
    for _ in [0:index.size] do
      if hi : i < index.size then
        if index[i] == 0 then
          index := index.set i (k.toUInt64 + 1).toNat hi
          break
      i := (i + 1) &&& (index.size - 1)
  return index

/-- `w` with these programs registered. -/
def Worker.withPrograms (w : Worker) (programs : Array ByteArray) : Worker :=
  { w with programs := programs, index := indexOf programs }

/-- Worker `w` as it is once it answered that it did not hold an account it was to hold for a transaction
(`worker`): then it registers none of the programs sent with it (`register`, which `Worker.request` took as
registered there), and forgets whatever it held of them. So they are not held there; and it is to forget
them with its next transaction too (`dropFirst`), in case one it had in hand after that one registered one of
them itself, without its code. -/
def Worker.unregister (w : Worker) (register : Array ByteArray) : Worker := Id.run do
  if register.size == 0 then
    return w
  let mut kept : Array ByteArray := Array.emptyWithCapacity w.programs.size
  for p in w.programs do
    let mut named := false
    for key in register do
      if p.extract 0 32 == key then
        named := true
    if !named then
      kept := kept.push p
  let mut drops := w.dropFirst
  for key in register do
    drops := drops.push key
  return { w.withPrograms kept with dropFirst := drops }

/-- Where among worker `w`'s programs this version of a program is (`versionOf`: the first 48 bytes of each),
or `Sbpf.notFound`. -/
def Worker.positionOf (w : Worker) (version : ByteArray) : Nat := Id.run do
  if version.size != 48 then
    return Sbpf.notFound
  let mut i := (Wire.u64 version 0 * (0x9E3779B97F4A7C15 : UInt64) >>> 20).toNat &&& (w.index.size - 1)
  for _ in [0:w.index.size] do
    let e := if h : i < w.index.size then w.index[i] else 0
    if e == 0 then
      return Sbpf.notFound
    if h : e - 1 < w.programs.size then
      let p := w.programs[e - 1]
      if p.size >= 48 && Wire.u64 p 0 == Wire.u64 version 0 && Wire.u64 p 8 == Wire.u64 version 8
          && Wire.u64 p 16 == Wire.u64 version 16 && Wire.u64 p 24 == Wire.u64 version 24
          && Wire.u64 p 32 == Wire.u64 version 32 && Wire.u64 p 40 == Wire.u64 version 40 then
        return e - 1
    i := (i + 1) &&& (w.index.size - 1)
  return Sbpf.notFound

/-- Whether worker `w` has registered this version of a program. -/
def Worker.has (w : Worker) (version : ByteArray) : Bool := w.positionOf version != Sbpf.notFound

/-- The slot a worker's program (an entry of `Worker.programs`) was last called in there (0: not known). -/
def stampAt (entry : ByteArray) : UInt64 := if entry.size >= 56 then Wire.u64 entry 48 else 0

/-- The bytes of code of a worker's program (an entry of `Worker.programs`: its size, in `versionOf`). -/
def codeBytesAt (entry : ByteArray) : UInt64 := if entry.size >= 48 then Wire.u64 entry 40 else 0

/-- How many bytes of the upgradeable loader's programs' code a worker holds, at most, by default. Each program
counts as its program data account's size (`codeBytesAt`: its code, and the room kept for it to grow, which
its registration holds too); what a registration holds besides (its instructions read, its machine code)
is not counted, so the memory bounded is about 1.2 to 4 times as much (deploy/ec2/bench/program_load.lean). -/
def programCacheDefault : UInt64 := 1073741824

/-- The positions of `programs` (a worker's) not called in `slot`, those called there least lately first, and
of those called in the same slot, in the order they are held (a merge sort, bottom up, by `stampAt`). -/
def leastLately (programs : Array ByteArray) (slot : UInt64) : Array Nat := Id.run do
  let mut a : Array Nat := Array.emptyWithCapacity programs.size
  let mut stamps : Array UInt64 := Array.emptyWithCapacity programs.size
  for hk : k in [0:programs.size] do
    let st := stampAt programs[k]
    if st != slot then
      a := a.push k
  for k in a do
    stamps := stamps.push (if h : k < programs.size then stampAt programs[k] else 0)
  let mut width := 1
  while width < a.size do
    let mut merged : Array Nat := Array.emptyWithCapacity a.size
    let mut mergedStamps : Array UInt64 := Array.emptyWithCapacity a.size
    let mut start := 0
    while start < a.size do
      let mid := min (start + width) a.size
      let stop := min (start + 2 * width) a.size
      let mut i := start
      let mut j := mid
      while i < mid || j < stop do
        let si := if h : i < stamps.size then stamps[i] else 0
        let sj := if h : j < stamps.size then stamps[j] else 0
        -- (the left one first when as late: in the order held)
        if i < mid && (j >= stop || si <= sj) then
          merged := merged.push (if h : i < a.size then a[i] else 0)
          mergedStamps := mergedStamps.push si
          i := i + 1
        else if j < stop then
          merged := merged.push (if h : j < a.size then a[j] else 0)
          mergedStamps := mergedStamps.push sj
          j := j + 1
        else
          break
      start := stop
    a := merged
    stamps := mergedStamps
    width := 2 * width
  return a

/-- Of `programs` (a worker's, which hold `total` bytes of code), those to forget so that what is left holds
at most three quarters of `budget`, those called there least lately first, none called in `slot` (the block
being sent): their positions. Sorted once (`leastLately`), then taken from the front. -/
def evictions (programs : Array ByteArray) (total budget slot : UInt64) : Array Bool := Id.run do
  let mut out : Array Bool := Array.replicate programs.size false
  let mut left := total
  let goal := budget / 4 * 3
  for k in leastLately programs slot do
    if left <= goal then
      break
    if h : k < out.size then
      out := out.set k true h
      left := left - min left (codeBytesAt (if hp : k < programs.size then programs[k] else ByteArray.empty))
  return out

/-- The programs of the upgradeable loader among a transaction's accounts whose code worker `w` lacks, at the
version the executor's machine `m` has registered: the programs, and the addresses of their code. -/
def Worker.lacks (w : Worker) (m : Sbpf.Machine) (accounts : Array Sbpf.Account) : Array ByteArray × Array ByteArray := Id.run do
  let mut programs : Array ByteArray := Array.emptyWithCapacity 2
  let mut holders : Array ByteArray := Array.emptyWithCapacity 2
  for a in accounts do
    if a.owner == Sbpf.loaderId && Sbpf.loaderKind a == 2 then
      if !(w.has (versionOf m a.key)) then
        programs := programs.push a.key
        holders := holders.push (a.data.extract 4 36)
  return (programs, holders)

/-- Worker `w` once it has registered the programs `keys` (`registerMessage`), at the versions the executor's
machine `m` has, none called there yet (`stampAt` 0: the first it forgets, past its bound). -/
def Worker.warmed (w : Worker) (m : Sbpf.Machine) (keys : Array ByteArray) : Worker := Id.run do
  let mut programs := w.programs
  for key in keys do
    let v := versionOf m key
    if v.size == 48 && !(w.has v) then
      programs := programs.push (Wire.putU64 v 0)
  return w.withPrograms programs

/-- The tag of a file of `warmProgramsOf` (`--warm-programs`). -/
def warmProgramsMagic : ByteArray := "warmprg1".toUTF8

/-- The programs the workers `pool` hold (`Parallel.Worker.programs`), each once, those called last first: a
tag, how many, their addresses (32 bytes each). -/
def warmProgramsOf (pool : Array Worker) : ByteArray := Id.run do
  let mut entries : Array ByteArray := Array.emptyWithCapacity 1024
  for w in pool do
    for p in w.programs do
      if p.size >= 56 then
        let key := p.extract 0 32
        let mut at_ := entries.size
        for hk : k in [0:entries.size] do
          if at_ == entries.size && entries[k].extract 0 32 == key then
            at_ := k
        if h : at_ < entries.size then
          if stampAt p > stampAt entries[at_] then
            entries := entries.set at_ p h
        else
          entries := entries.push p
  -- (called least lately first: so taken from the back)
  let order := leastLately entries 0xFFFFFFFFFFFFFFFF
  let mut out := ByteArray.emptyWithCapacity (16 + 32 * order.size)
  out := Wire.putU64 (out ++ warmProgramsMagic) order.size.toUInt64
  let mut k := order.size
  while k > 0 do
    k := k - 1
    let e := if h : k < order.size then order[k] else 0
    if h : e < entries.size then
      out := out ++ entries[e].extract 0 32
  return out

/-- The addresses a file of `warmProgramsOf` holds; none if it is not one, or is cut short. -/
def warmProgramKeys (file : ByteArray) : Array ByteArray := Id.run do
  if file.size < 16 || file.extract 0 8 != warmProgramsMagic then
    return Array.emptyWithCapacity 0
  let n := Wire.u64 file 8
  if n > (file.size.toUInt64 - 16) / 32 then
    return Array.emptyWithCapacity 0
  let mut keys : Array ByteArray := Array.emptyWithCapacity n.toNat
  for k in [0:n.toNat] do
    keys := keys.push (file.extract (16 + 32 * k) (16 + 32 * k + 32))
  return keys

/-- What of a transaction's accounts goes to worker `w`, in a block of `slot`: those it names and its tables'
(`declared` of them), and the code of the programs `register` (fetched for it), which it registers again, at
the versions the executor's machine `m` has; a program account of the first two loaders it holds, and an
account it holds for the block (`holds`, for each of the declared), go by their addresses. The programs it
holds that the transaction calls are noted as called in `slot`; and if those it holds come to more than
`budget` bytes of code (0: no bound), it is to forget those called there least lately first (`evictions`),
none called in this block, until they come to three quarters of it; and first, those it is to forget whatever
it holds of them (`w.dropFirst`). Returns the worker as it will be, the accounts and how each goes, and the
programs to forget, for `txMessage` (or `sendTx`, with `w.forget`). -/
def Worker.request (w : Worker) (m : Sbpf.Machine) (accounts : Array Sbpf.Account) (declared : Nat)
    (register : Array ByteArray) (holds : Array Bool) (budget slot : UInt64) :
    Worker × Array Sbpf.Account × ByteArray × Array ByteArray := Id.run do
  let mut programs := w.programs
  let mut held := w.held
  let mut out : Array Sbpf.Account := Array.emptyWithCapacity accounts.size
  let mut how := ByteArray.emptyWithCapacity accounts.size
  for key in register do
    let mut others : Array ByteArray := Array.emptyWithCapacity programs.size
    for p in programs do
      if p.extract 0 32 != key then
        others := others.push p
    programs := others.push (Wire.putU64 (versionOf m key) slot)
  for hk : k in [0:accounts.size] do
    let a := accounts[k]
    -- (beyond its own: only the code of the programs to register)
    let mut leaveOut : Bool := k >= declared
    if leaveOut then
      for key in register do
        let at_ := Bank.find accounts key
        if h : at_ < accounts.size then
          if accounts[at_].data.extract 4 36 == a.key then
            leaveOut := false
    if !leaveOut then
      let byKey := a.executable && (a.owner == Bank.loaderV1 || a.owner == Bank.loaderV2)
      let mut has := false
      if byKey then
        for x in held do
          if x == a.key then
            has := true
      -- (as held for the block first: a transaction the worker has in hand may have changed it since it was
      -- kept; and the worker keeps a program account only when it is sent whole, so only then is it noted as
      -- kept. Noted as kept when it went as held for the block, it went by its address alone to a worker that
      -- did not keep it: mainnet block 477172274, upstream d82de63)
      let by_ : UInt8 := if (if hh : k < holds.size then holds[k] else false) then 2 else if has then 1 else 0
      if byKey && by_ == 0 then
        held := held.push a.key
      out := out.push a
      how := how.push by_
  let mut w2 := if register.size != 0 then w.withPrograms programs else w
  -- (the programs it holds that this transaction calls: called in this block)
  for hk : k in [0:min declared accounts.size] do
    let a := accounts[k]'(Nat.lt_of_lt_of_le hk.upper (Nat.min_le_right _ _))
    if a.owner == Sbpf.loaderId && Sbpf.loaderKind a == 2 then
      let at_ := w2.positionOf (versionOf m a.key)
      if h : at_ < w2.programs.size then
        if stampAt w2.programs[at_] != slot then
          w2 := { w2 with programs := w2.programs.set at_ (Wire.putU64 (w2.programs[at_].extract 0 48) slot) h }
  -- (those changed since it registered them; then, beyond its bound, those called there least lately: only
  -- when it registers more)
  let mut drop : Array ByteArray := w.dropFirst
  if budget != 0 && register.size != 0 then
    let mut total : UInt64 := 0
    for p in w2.programs do
      total := total + codeBytesAt p
    if total > budget then
      let evicted := evictions w2.programs total budget slot
      let mut kept : Array ByteArray := Array.emptyWithCapacity w2.programs.size
      for hk : k in [0:w2.programs.size] do
        if (if h : k < evicted.size then evicted[k] else false) then
          drop := drop.push (w2.programs[k].extract 0 32)
        else
          kept := kept.push w2.programs[k]
      w2 := w2.withPrograms kept
  return ({ w2 with held := held, forget := false, dropFirst := Array.emptyWithCapacity 0 }, out, how, drop)

/-- Where the account at `key` is among `accounts`: at `hint` if it is there, as it nearly always is (an
account stays where it was unless one before it closed), else wherever it is. -/
def findNear (accounts : Array Sbpf.Account) (key : ByteArray) (hint : Nat) : Nat :=
  if h : hint < accounts.size then (if accounts[hint].key == key then hint else Bank.find accounts key)
  else Bank.find accounts key

/-- A worker's answer: whether the transaction was charged, why it failed, its fee, units, limit and loaded
bytes, and the accounts it changed. -/
def answer (r : Bank.Receipt) (before : Array Sbpf.Account) : ByteArray := Id.run do
  let mut b := Wire.putU64 (Wire.putU64 (Wire.putU64 (Wire.putU64 (putBytes (ByteArray.empty.push (if r.charged then 1 else 0)) r.error.toUTF8)
    r.fee) r.units) r.limit) r.loaded
  let mut changed : Array Sbpf.Account := Array.emptyWithCapacity 8
  for hk : k in [0:before.size] do
    let a := before[k]
    -- (an account no longer among them was closed: it is absent now)
    let found := findNear r.bank.accounts a.key k
    let now := if h : found < r.bank.accounts.size then r.bank.accounts[found] else absent a.key
    if !(same a now) then
      changed := changed.push now
  b := Fast.push32 b changed.size.toUInt64
  for a in changed do
    b := putAccount b a
  return b

/-- The receipt an answer stands for, on `bank` whose accounts are those sent (the changed ones put in). -/
def receiptOf (b : ByteArray) (bank : Bank.Bank) : Bank.Receipt := Id.run do
  let (error, o1) := bytesAt b 1
  let fee := Wire.u64 b o1.toNat
  let units := Wire.u64 b (o1 + 8).toNat
  let limit := Wire.u64 b (o1 + 16).toNat
  let loaded := Wire.u64 b (o1 + 24).toNat
  let count := (Wire.u32 b (o1 + 32).toNat).toNat
  let mut o := o1 + 36
  let mut accounts := bank.accounts
  for _ in [0:count] do
    let (a, next) := accountAt b o
    o := next
    let at_ := Bank.find accounts a.key
    accounts := if h : at_ < accounts.size then accounts.set at_ a h else accounts.push a
  return ⟨String.fromUTF8! error, Wire.u8 b 0 == 1, fee, units, limit, loaded, Array.emptyWithCapacity 0, ByteArray.empty,
    { bank with accounts := accounts }, "", Array.emptyWithCapacity 0, Array.emptyWithCapacity 0⟩

/-- An answer followed by when the worker was busy (microseconds; `receiptOf` reads nothing past the
accounts): how long it worked after it sent its answer before this one (on what it keeps for the block),
when it sent that answer and when it began this transaction (`Sys.nowUs`: the monotonic clock, the same in
every process; 0 for no answer before), and last how long it took over the transaction, from its message to
the answer. Only clocks are read: nothing is decided by them. -/
def withTimes (b : ByteArray) (after answered began took : UInt64) : ByteArray :=
  Wire.putU64 (Wire.putU64 (Wire.putU64 (Wire.putU64 b after) answered) began) took

/-- How long the worker took, by an answer (`withTimes`; 0 if it does not say). -/
def tookOf (b : ByteArray) : UInt64 :=
  if b.size >= 45 then Wire.u64 b (b.size - 8) else 0

/-- The rest of what an answer says of its worker's time (`withTimes`): how long it worked after its answer
before, when it sent that answer, and when it began this transaction (all 0 if it does not say: an answer
is 41 bytes at least). -/
def timesOf (b : ByteArray) : UInt64 × UInt64 × UInt64 :=
  if b.size >= 73 then (Wire.u64 b (b.size - 32), Wire.u64 b (b.size - 24), Wire.u64 b (b.size - 16)) else (0, 0, 0)

/-! What a worker says of the programs it loaded for a transaction, with its answer: where a block's time
went that the executor waited for (`RunReplay.step`'s `accounts read`). Only clocks are read: nothing is
decided by them. -/

/-- A worker's programs, for one transaction: how many it registered (read and verified, `withPrograms`) and in
how many µs, the largest of them (its code's bytes and its address); and if the machine code of a program it
ran grew (runs translated as they first ran, `Program.extend`), the µs of the transaction, and the program whose
code grew most (by how many bytes, and its address); and by how many bytes all their machine code grew (`grewAll`:
translating is a pure function the clock cannot be read inside, so what it made is counted, not its time). -/
structure Loads where
  count : UInt64
  us : UInt64
  bytes : UInt64
  key : ByteArray
  coldUs : UInt64
  grew : UInt64
  grewKey : ByteArray
  grewAll : UInt64

def Loads.none : Loads := ⟨0, 0, 0, ByteArray.empty, 0, 0, ByteArray.empty, 0⟩

/-- `Sys.nowUs`, read once `n` is worked out: pure work is otherwise done where its result is first needed,
which may be after the clock is read. -/
def clockAfter (n : Nat) : IO UInt64 := do
  if n == 0xFFFFFFFFFFFFFFFF then
    IO.eprintln "(never)"
  Sys.nowUs

/-- The bytes `Loads` takes in an answer (`withLoads`). -/
def loadsBytes : Nat := 48 + 64

/-- 32 bytes: `key`, or zeros. -/
def key32 (key : ByteArray) : ByteArray := if key.size == 32 then key else Sbpf.zeros ByteArray.empty 32

/-- An answer followed by `l` (then `withTimes`: `loadsOf` reads it before those). -/
def withLoads (b : ByteArray) (l : Loads) : ByteArray :=
  let head := Wire.putU64 (Wire.putU64 (Wire.putU64 (Wire.putU64 b l.count) l.us) l.bytes) l.coldUs ++ key32 l.key
  Wire.putU64 (Wire.putU64 head l.grew ++ key32 l.grewKey) l.grewAll

/-- What an answer (`withLoads`, then `withTimes`) says of the programs its worker loaded (`Loads.none` if it
does not say). -/
def loadsOf (b : ByteArray) : Loads :=
  if b.size >= 41 + loadsBytes + 32 then
    let o := b.size - 32 - loadsBytes
    ⟨Wire.u64 b o, Wire.u64 b (o + 8), Wire.u64 b (o + 16), b.extract (o + 32) (o + 64), Wire.u64 b (o + 24),
      Wire.u64 b (o + 64), b.extract (o + 72) (o + 104), Wire.u64 b (o + 104)⟩
  else Loads.none

/-- What registering took (`us`) on a machine that had `from_` programs registered and now is `m`: the programs
it registered, the largest of them. -/
def registeredIn (from_ : Nat) (m : Sbpf.Machine) (us : UInt64) : Loads := Id.run do
  let mut l := { Loads.none with us := us }
  for hi : i in [from_:m.ids.size] do
    if h : i < m.programs.size then
      let bytes := (max m.programs[i].holderSize m.programs[i].elf.size).toUInt64
      l := { l with count := l.count + 1 }
      if bytes >= l.bytes then
        l := { l with bytes := bytes, key := m.ids[i]'hi.upper }
  return l

/-- The bytes of machine code each of `accounts` (those that are programs registered in `m`) holds. -/
def codeHeld (m : Sbpf.Machine) (accounts : Array Sbpf.Account) : Array UInt64 := Id.run do
  let mut out : Array UInt64 := Array.emptyWithCapacity accounts.size
  for a in accounts do
    let mut held : UInt64 := 0
    if a.executable then
      let at_ := m.find a.key
      if h : at_ < m.programs.size then
        let p := m.programs[at_]
        if p.native != 0 then
          held := Jit.held (p.native - Jit.entryAt.toUInt64) p.count
    out := out.push held
  return out

/-- `l` with the machine code a transaction that took `us` grew by noted (`codeHeld` before and after it). -/
def Loads.grown (l : Loads) (accounts : Array Sbpf.Account) (before after : Array UInt64) (us : UInt64) : Loads := Id.run do
  let mut out := l
  for hk : k in [0:accounts.size] do
    let b := if h : k < before.size then before[k] else 0
    let a := if h : k < after.size then after[k] else 0
    if a > b then
      out := { out with coldUs := us, grewAll := out.grewAll + (a - b) }
      if a - b > out.grew then
        out := { out with grew := a - b, grewKey := accounts[k].key }
  return out

/-- `m` with no program registered (their machine code given back first). -/
def forgetPrograms (m0 : Sbpf.Machine) : Sbpf.Machine :=
  let m := m0.trim 0 0
  { Sbpf.Machine.create m.clock m.budget with
    sysvars := m.sysvars, blockhash := m.blockhash, lamportsPerSignature := m.lamportsPerSignature, stakes := m.stakes,
    features := m.features, interpret := m.interpret, tokenNative := m.tokenNative, heap := m.heap, cap := m.cap }

/-- The lattice hashes (2048 bytes each, `LtHash`) of `inputs` from `start` to `stop` (each an account as
`LtHash.accountInput` gives it), one after another: by BLAKE3's own code at `native` if that is not 0
(`--blake3 native`: `Blake3.latticeNative`), else by the Lean code. The same bytes either way. -/
def hashes (inputs : Array ByteArray) (start stop : Nat) (native : UInt64) : ByteArray := Id.run do
  if native != 0 then
    return Blake3.latticeNative native inputs start stop
  let mut part : Array ByteArray := Array.emptyWithCapacity (stop - start)
  for hk : k in [0:inputs.size] do
    if start <= k && k < stop then
      part := part.push inputs[k]
  -- (each root's 2048 bytes written into `out` as they are made: `Blake3.Node.bytesInto`)
  let mut out := ByteArray.emptyWithCapacity (2048 * part.size)
  for r in Blake3.rootNodes part Fast.quick do
    out := r.bytesInto out 2048 Fast.quick
  return out

/-- Those `hashes` for a worker to work out (message 4). -/
def hashMessage (inputs : Array ByteArray) (start stop : Nat) : ByteArray := Id.run do
  -- (made with room for all of it: grown as it fills, it would be copied again and again)
  let mut size : UInt64 := 5
  for hk : k in [0:inputs.size] do
    if start <= k && k < stop then
      size := size + 4 + inputs[k].size.toUInt64
  let mut b := Fast.push32 ((ByteArray.emptyWithCapacity size.toNat).push 4) (stop - start).toUInt64
  for hk : k in [0:inputs.size] do
    if start <= k && k < stop then
      b := putBytes b inputs[k]
  return b

/-- Sends `hashMessage inputs start stop` on ring `r` (tag 0), written straight into its slot: no message is made
first. False, as `Ipc.Ring.push` says, if the ring is full or the message does not fit a slot; false too, sending
nothing, if it would come to `messageMost` less 64 bytes or more. -/
def sendHashMessage (r : Ipc.Ring) (inputs : Array ByteArray) (start stop : Nat) : IO Bool := do
  let mut size : UInt64 := 5
  for hk : k in [0:inputs.size] do
    if start <= k && k < stop then
      size := size + 4 + inputs[k].size.toUInt64
  if size + 64 >= messageMost then
    return false
  let at_ ← r.claim size
  if at_ == 0 then
    return false
  Mem.store8 at_ 4
  Mem.store32 (at_ + 1) (stop - start).toUInt64
  let mut p := at_ + 5
  for hk : k in [0:inputs.size] do
    if start <= k && k < stop then
      Mem.store32 p inputs[k].size.toUInt64
      p ← putAt (p + 4) inputs[k]
  r.publish 0 size
  return true

/-- Sends the `hashMessage` of these accounts' `LtHash.accountInput`s on ring `r` (tag 0), each input written
straight into the ring's slot from the account: neither the inputs nor the message are made. False as
`sendHashMessage` says. -/
def sendHashInputs (r : Ipc.Ring) (accounts : Array Sbpf.Account) : IO Bool := do
  let mut size : UInt64 := 5
  for a in accounts do
    size := size + 4 + 9 + a.data.size.toUInt64 + a.owner.size.toUInt64 + a.key.size.toUInt64
  if size + 64 >= messageMost then
    return false
  let at_ ← r.claim size
  if at_ == 0 then
    return false
  Mem.store8 at_ 4
  Mem.store32 (at_ + 1) accounts.size.toUInt64
  let mut p := at_ + 5
  for a in accounts do
    -- (`LtHash.accountInput`: the lamports, the data, whether it is executable, the owner, the address)
    Mem.store32 p (9 + a.data.size.toUInt64 + a.owner.size.toUInt64 + a.key.size.toUInt64)
    Mem.store64 (p + 4) a.lamports
    p ← putAt (p + 12) a.data
    Mem.store8 p (if a.executable then 1 else 0)
    p ← putAt (p + 1) a.owner
    p ← putAt p a.key
  r.publish 0 size
  return true

/-- The next message of `r`, looked for `tries` times before giving up: waking a process that sleeps takes
longer than a transaction often does, and there are cores to spare. -/
def spinPop (r : Ipc.Ring) (tries : Nat) : IO (Option Ipc.Msg) := do
  for _ in [0:tries] do
    if !(← r.isEmpty) then
      return ← r.pop
  return none

/-- How the process `pid`, a child of this one, ended ("" if it has not: 0 is not looked at). It is reaped if it
has; one that is not a child, or was reaped before, has ended too. -/
def ended (pid : UInt64) : IO String := do
  if pid == 0 then
    return ""
  let st := Sys.scratch 8
  let p := Unsafe.addr st
  Mem.store64 (p + 24) 0
  -- wait4(pid, &status, WNOHANG, NULL)
  let r ← Sys.syscall 61 pid (p + 24) 1 0 0 0
  if r == 0 then
    return ""
  if Sys.isErr r then
    return "has ended"
  let status := (← Mem.load64 (p + 24)) &&& 0xFFFF
  if (status &&& 0x7F) != 0 then
    return s!"was killed by signal {status &&& 0x7F}"
  return s!"exited with code {status >>> 8}"

/-- Whether a stop (SIGTERM or SIGINT, held back by `Sys.holdStopSignals`) is waiting; it is left there, for
`Sys.stopAsked` to take. -/
def stopWaiting : IO Bool := do
  let set := Sys.scratch 8
  let p := Unsafe.addr set
  Mem.store64 (p + 24) 0
  -- rt_sigpending(set, 8)
  let r ← Sys.syscall 127 (p + 24) 8 0 0 0 0
  if Sys.isErr r then
    return false
  return ((← Mem.load64 (p + 24)) &&& Sys.stopSignals) != 0

/-- How long a stop asked for waits for answers that do not come, from when the wait first timed out (ms). -/
def stopPatience : UInt64 := 5000

/-- Why answers waited for from the workers of `pool` may never come, `waited` ms after the wait first timed out:
a worker has ended, or a stop was asked for (with `--live`) and none has come for `stopPatience`. "" if neither.
Looked at only when a wait times out, never as answers come. -/
def stuck (pool : Array Worker) (waited : UInt64) : IO String := do
  for hj : j in [0:pool.size] do
    let how ← ended pool[j].pid
    if how != "" then
      return s!"worker {j} (pid {pool[j].pid}) {how}"
  if waited >= stopPatience then
    if ← stopWaiting then
      return s!"a stop was asked for, and the workers have not answered in {waited / 1000} s"
  return ""

/-- Stops the executor in the block of `slot`, for `why` (`stuck`): the block is not committed. It is said on
stderr and, with `--live`, in `stopFile` (the status the node publishes), as `leansol replay` says any stop. -/
def abandon (stopFile : String) (slot : UInt64) (why : String) : IO Unit := do
  let said := s!"slot {slot}: {why}; the block is abandoned, not committed"
  if stopFile != "" then
    let _ ← Sys.writeFileAtomic stopFile s!"\{\"slot\": {slot}, \"stopped\": true, \"why\": {Json.quote said}, \"at\": {← Sys.nowMs}}".toUTF8
  IO.eprintln s!"leansol replay: {said}"
  Sys.exit 1

/-- After a wait for answers from the workers of `pool` timed out: when it first did (`since`, 0 if this is the
first time), and the executor stopped (`abandon`) if they may never come (`stuck`). -/
def timedOut (pool : Array Worker) (since : UInt64) (stopFile : String) (slot : UInt64) : IO UInt64 := do
  let now ← Sys.monoMs
  let first := if since == 0 then now else since
  let why ← stuck pool (now - first)
  if why != "" then
    abandon stopFile slot why
  return first

/-- The `hashes` of all of `inputs`, the workers of `pool` (if any, and there are enough) each working out a
share of them, of about as many bytes. A worker that has ended stops the executor (`timedOut`), in the block
of `slot`. -/
def hashAll (pool : Array Worker) (inputs : Array ByteArray) (stopFile : String) (slot : UInt64) (native : UInt64) :
    IO ByteArray := do
  let shares := if pool.size != 0 && inputs.size >= 64 then pool.size else 1
  let mut total : UInt64 := 1
  for x in inputs do
    total := total + x.size.toUInt64
  let mut bounds : Array Nat := Array.emptyWithCapacity (shares + 1)
  bounds := bounds.push 0
  let mut bytes : UInt64 := 0
  for hk : k in [0:inputs.size] do
    if bounds.size < shares && bytes * shares.toUInt64 >= total * bounds.size.toUInt64 then
      bounds := bounds.push k
    bytes := bytes + inputs[k].size.toUInt64
  while bounds.size <= shares do
    bounds := bounds.push inputs.size
  let mut sentTo : Array Bool := Array.emptyWithCapacity shares
  for hj : j in [0:shares] do
    let mut sent := false
    if hw : j < pool.size ∧ j + 1 < bounds.size then
      if shares > 1 then
        sent ← sendHashMessage pool[j].ask inputs bounds[j] bounds[j + 1]
    sentTo := sentTo.push sent
  let mut outs := ByteArray.emptyWithCapacity (2048 * inputs.size)
  for hj : j in [0:sentTo.size] do
    let mut got : Option Ipc.Msg := none
    if hw : j < pool.size then
      if sentTo[j] then
        let mut since : UInt64 := 0
        while got.isNone do
          got ← spinPop pool[j].hear 20000
          if got.isNone then
            got ← pool[j].hear.recv 1000
            if got.isNone then
              since ← timedOut pool since stopFile slot
    if hb : j + 1 < bounds.size then
      let part := match got with | some m => m.data | none => hashes inputs bounds[j] bounds[j + 1] native
      -- (the first part is taken as it is, not copied: with no workers, or few inputs, it is all of them)
      outs := if outs.size == 0 then part else outs ++ part
  return outs

/-- Where `key` goes in a worker's accounts for the block (`slots`, open-addressed, each an index into `accounts`
plus one, or 0): its place, and the index of its account if it is there (else `Sbpf.notFound`). -/
def cachePlace (slots : Array Nat) (accounts : Array Sbpf.Account) (key : ByteArray) : Nat × Nat := Id.run do
  let mask := slots.size - 1
  let mut i := (Wire.u64 key 0 * (0x9E3779B97F4A7C15 : UInt64) >>> 20).toNat &&& mask
  for _ in [0:slots.size] do
    let e := if h : i < slots.size then slots[i] else 0
    if e == 0 then
      return (i, Sbpf.notFound)
    if h : e - 1 < accounts.size then
      if accounts[e - 1].key == key then
        return (i, e - 1)
    i := (i + 1) &&& mask
  return (i, Sbpf.notFound)

/-- `a` among them, in place of what was there at its address (the table doubling when three quarters full). -/
def cachePut (slots0 : Array Nat) (accounts0 : Array Sbpf.Account) (a : Sbpf.Account) : Array Nat × Array Sbpf.Account := Id.run do
  let mut slots := slots0
  let mut accounts := accounts0
  if 4 * accounts.size.toUInt64 >= 3 * slots.size.toUInt64 then
    slots := Array.replicate (2 * slots.size.toUInt64).toNat 0
    for hk : k in [0:accounts.size] do
      let (i, _) := cachePlace slots accounts accounts[k].key
      if h : i < slots.size then
        slots := slots.set i (k.toUInt64 + 1).toNat h
  let (i, at_) := cachePlace slots accounts a.key
  if h : at_ < accounts.size then
    accounts := accounts.set at_ a h
  else if h : i < slots.size then
    slots := slots.set i (accounts.size.toUInt64 + 1).toNat h
    accounts := accounts.push a
  return (slots, accounts)

/-- The accounts of a transaction for a worker (`txMessage`, from their count at `o0`), as the worker has them:
each sent whole (a program account of the first two loaders is then kept, in `heldKeys` and `held`), or by
its address, from those kept or from those held for the block (`slots` and `holding`, see `cachePlace`).
Returns them, the program accounts kept then, where the message goes on, and whether one that was to be
there is not (upstream d82de63: one sent as kept that the worker did not keep was left out, and the accounts
after it moved up one place). -/
def accountsOf (b : ByteArray) (o0 : UInt64) (heldKeys0 : Array ByteArray) (held0 : Array Sbpf.Account) (slots : Array Nat)
    (holding : Array Sbpf.Account) : Array Sbpf.Account × Array ByteArray × Array Sbpf.Account × UInt64 × Bool := Id.run do
  let count := (Wire.u32 b o0.toNat).toNat
  let mut o := o0 + 4
  let mut heldKeys := heldKeys0
  let mut held := held0
  let mut accounts : Array Sbpf.Account := Array.emptyWithCapacity count
  let mut missing := false
  for _ in [0:count] do
    let by_ := Wire.u8 b o.toNat
    if by_ == 0 then
      let (a, next) := accountAt b (o + 1)
      o := next
      accounts := accounts.push a
      if a.executable && (a.owner == Bank.loaderV1 || a.owner == Bank.loaderV2) then
        heldKeys := heldKeys.push a.key
        held := held.push a
    else
      let key := b.extract (o + 1).toNat (o + 33).toNat
      o := o + 33
      -- (the one kept last)
      let mut at_ := if by_ == 1 then held.size else (cachePlace slots holding key).2
      if by_ == 1 then
        for h : k in [0:heldKeys.size] do
          if heldKeys[k] == key then
            at_ := k
      let from_ := if by_ == 1 then held else holding
      if h : at_ < from_.size then
        accounts := accounts.push from_[at_]
      else
        missing := true
  return (accounts, heldKeys, held, o, missing)

/-- The worker transaction `deps` (what it waits for) lets go to before those are kept: the one all of them
not kept went to, none changing an address table (`writesTable`); `idle` if there is none, or none is left. -/
def follows (deps : Array Nat) (onWorker : Array Nat) (writesTable : Array Bool) : Nat := Id.run do
  let mut w := idle
  for d in deps do
    let at_ := if h : d < onWorker.size then onWorker[d] else idle
    if at_ != kept then
      if at_ >= 64 || (if h : d < writesTable.size then writesTable[d] else true) then
        return idle
      if w != idle && w != at_ then
        return idle
      w := at_
  return w

/-- Sends `m` on `r`, waiting while it is full (an answer must not be lost). -/
def send (r : Ipc.Ring) (m : ByteArray) : IO Unit := do
  while !(← r.push 0 m) do
    IO.sleep 1

/-- Which transactions may change an address table that some transaction of the block uses (each has as many
tables as `lookups` says, its first accounts; `places` as `plan` gives them). -/
def tableWriters (uses : Array (Array (ByteArray × Bool))) (places : Array (Array Nat)) (lookups : Array Nat) (size : Nat) : Array Bool := Id.run do
  let mut tables : Array Bool := Array.replicate size false
  for hi : i in [0:places.size] do
    let count := if hl : i < lookups.size then lookups[i] else 0
    for hj : j in [0:places[i].size] do
      if j < count then
        if ht : places[i][j] < tables.size then
          tables := tables.set places[i][j] true ht
  let mut out : Array Bool := Array.emptyWithCapacity uses.size
  for hi : i in [0:uses.size] do
    let mine := if h : i < places.size then places[i] else Array.emptyWithCapacity 0
    let mut writes := false
    for hj : j in [0:uses[i].size] do
      if uses[i][j].2 then
        if h : j < mine.size then
          if ht : mine[j] < tables.size then
            if tables[mine[j]] then
              writes := true
    out := out.push writes
  return out

/-- Of a transaction's accounts (`mine` their places, `accounts` as read), which are alone at their place
(`firsts`), and which of those worker `wi` holds as the last sent that may change them leaves them (`holders`);
none if they are not as planned (`aligned`). -/
def holdsOf (mine : Array Nat) (firsts : Array ByteArray) (holders : Array UInt64) (accounts : Array Sbpf.Account)
    (aligned : Bool) (wi : Nat) : Array Bool × Array Bool := Id.run do
  let bit : UInt64 := (1 : UInt64) <<< wi.toUInt64
  let mut owns : Array Bool := Array.emptyWithCapacity mine.size
  let mut holds : Array Bool := Array.emptyWithCapacity mine.size
  for hk : k in [0:mine.size] do
    let at_ := mine[k]
    let own := aligned && (if hf : at_ < firsts.size then firsts[at_] else ByteArray.empty)
      == (if ha : k < accounts.size then accounts[k].key else ByteArray.empty)
    owns := owns.push own
    holds := holds.push (own && ((if hh : at_ < holders.size then holders[at_] else 0) &&& bit) != 0)
  return (owns, holds)

/-- `holders` once a transaction went to worker `wi`: what it reads, the worker holds too; what it may change
(`uses`), the worker alone. Of accounts not as planned, no worker is known to hold any. -/
def noteHolders (holders0 : Array UInt64) (mine : Array Nat) (owns : Array Bool) (uses : Array (ByteArray × Bool))
    (aligned : Bool) (wi : Nat) : Array UInt64 := Id.run do
  if !aligned then
    return Array.replicate holders0.size 0
  let bit : UInt64 := (1 : UInt64) <<< wi.toUInt64
  let mut holders := holders0
  for hk : k in [0:mine.size] do
    let at_ := mine[k]
    if hh : at_ < holders.size then
      if (if ho : k < owns.size then owns[k] else false) then
        holders := holders.set at_ (if (if hs : k < uses.size then uses[k].2 else true) then bit else holders[at_] ||| bit) hh
  return holders

/-- The places that those of `deps` (what a transaction waits for) not kept yet may write, as planned (`places`,
`uses`). -/
def pendingWrites (deps : Array Nat) (onWorker : Array Nat) (places : Array (Array Nat)) (uses : Array (Array (ByteArray × Bool))) :
    Array Nat := Id.run do
  let mut out : Array Nat := Array.emptyWithCapacity 8
  for d in deps do
    if (if h : d < onWorker.size then onWorker[d] else kept) != kept then
      let mine := if h : d < places.size then places[d] else Array.emptyWithCapacity 0
      let theirs := if h : d < uses.size then uses[d] else Array.emptyWithCapacity 0
      for hj : j in [0:mine.size] do
        if (if h : j < theirs.size then theirs[j].2 else true) then
          out := out.push mine[j]
  return out

/-- Whether a transaction goes to the worker now, `holdsOf` having given which of its accounts (`mine`) are
placed there (`owns`) and held (`holds`): at once if it waits for nothing (`early` false); sent ahead only with
every account placed, no code to go with it (`lacking`, how many programs), and every account that one of those
it waits for may write (`pending`: `pendingWrites`) held by the worker, as that one will leave it. Such an
account not held would go as the executor has it, from before that one ran. -/
def mayGo (early : Bool) (mine : Array Nat) (owns holds : Array Bool) (pending : Array Nat) (lacking : Nat) : Bool := Id.run do
  if !early then
    return true
  if lacking != 0 then
    return false
  for hk : k in [0:mine.size] do
    if !(if h : k < owns.size then owns[k] else false) then
      return false
    if !(if h : k < holds.size then holds[k] else false) then
      for at_ in pending do
        if at_ == mine[k] then
          return false
  return true

/-- Once transaction `u`, free to go, could not be sent (too large): it runs on the executor (`here`), and no worker
holds what it may write as it will leave it. Of accounts not as planned (`aligned` false), no worker is known to
hold any. -/
def runsHere (onWorker0 : Array Nat) (holders0 : Array UInt64) (u : Nat) (mine : Array Nat) (uses : Array (ByteArray × Bool))
    (aligned : Bool) : Array Nat × Array UInt64 := Id.run do
  let onWorker := if h : u < onWorker0.size then onWorker0.set u here h else onWorker0
  if !aligned then
    return (onWorker, Array.replicate holders0.size 0)
  let mut holders := holders0
  for hk : k in [0:mine.size] do
    if (if h : k < uses.size then uses[k].2 else true) then
      if h : mine[k] < holders.size then
        holders := holders.set mine[k] 0 h
  return (onWorker, holders)

/-- How many bytes of translated machine code a worker keeps. -/
def codeBudget : Nat := 268435456

-- ------------------------------------------------------------------------- where the time goes

/-- Where each worker's time went, by program: its calls (calls between programs included), its own units
(less those of the programs it called), and nanoseconds: each transaction's time split among its programs by
their own units, `cold` where the program's machine code grew in it (runs translated as they first ran),
`hot` where all it ran had been translated before. `fill` is the size of its machine code then, `about`
its instruction count, sBPF version and whether it has machine code at all (count << 16 | version << 8 | 1). -/
structure Usage where
  keys : Array ByteArray
  slots : Array Nat
  calls : Array UInt64
  units : Array UInt64
  hot : Array UInt64
  cold : Array UInt64
  fill : Array UInt64
  about : Array UInt64
  txs : UInt64
  ns : UInt64

def Usage.empty : Usage :=
  ⟨Array.emptyWithCapacity 1024, Array.replicate 16384 0, Array.emptyWithCapacity 1024, Array.emptyWithCapacity 1024,
    Array.emptyWithCapacity 1024, Array.emptyWithCapacity 1024, Array.emptyWithCapacity 1024, Array.emptyWithCapacity 1024, 0, 0⟩

/-- The place of `key` among `slots` (an open-addressed table of indexes into `keys`, one more), and its
index (`keys.size` if it is not there). -/
def usageAt (slots : Array Nat) (keys : Array ByteArray) (key : ByteArray) : Nat × Nat := Id.run do
  let mask := slots.size - 1
  let mut i := (Wire.u64 key 0 * (0x9E3779B97F4A7C15 : UInt64) >>> 20).toNat &&& mask
  for _ in [0:slots.size] do
    let e := if h : i < slots.size then slots[i] else 0
    if e == 0 then
      return (i, keys.size)
    if h : e - 1 < keys.size then
      if keys[e - 1] == key then
        return (i, e - 1)
    i := (i + 1) &&& mask
  return (i, keys.size)

@[inline] def valueAt (a : Array UInt64) (i : Nat) : UInt64 := if h : i < a.size then a[i] else 0

@[inline] def addAt (a : Array UInt64) (i : Nat) (v : UInt64) : Array UInt64 :=
  if h : i < a.size then a.set i (a[i] + v) h else a

/-- Adds a transaction that ran `frames` in `ns` nanoseconds on machine `m` (as it left it). -/
def Usage.add (u : Usage) (frames : Array Sbpf.Frame) (m : Sbpf.Machine) (ns : UInt64) : Usage := Id.run do
  let ⟨keys0, slots0, calls0, units0, hot0, cold0, fill0, about0, txs, total0⟩ := u
  let mut keys := keys0
  let mut slots := slots0
  let mut calls := calls0
  let mut units := units0
  let mut hot := hot0
  let mut cold := cold0
  let mut fill := fill0
  let mut about := about0
  let mut total : UInt64 := 0
  for f in frames do
    if f.depth == 1 then
      total := total + f.units
  for hi : i in [0:frames.size] do
    let f := frames[i]
    -- (its own units: less those of the frames one deeper that follow it, up to the next that is not deeper)
    let mut own := f.units
    let mut inside := true
    for hj : j in [i + 1:frames.size] do
      let g := frames[j]
      if inside && g.depth <= f.depth then
        inside := false
      if inside && g.depth == f.depth + 1 then
        own := own - min own g.units
    let (place, found) := usageAt slots keys f.program
    let mut k := found
    if k == keys.size && keys.size < 12000 then
      slots := if h : place < slots.size then slots.set place (keys.size + 1) h else slots
      keys := keys.push f.program
      calls := calls.push 0
      units := units.push 0
      hot := hot.push 0
      cold := cold.push 0
      fill := fill.push 0
      about := about.push 0
    let share := if total != 0 then ns * own / total else ns / frames.size.toUInt64
    let at_ := m.find f.program
    let mut now : UInt64 := 0
    let mut info : UInt64 := 0
    if h : at_ < m.programs.size then
      let p := m.programs[at_]
      let base := p.native - Jit.entryAt.toUInt64
      -- (the bytes of its runs, and of their ways out, translated so far)
      now := if p.native != 0 then Fast.codeRead base - (Jit.startOf p.count).toUInt64 + Fast.codeRead (base + 8) - (Jit.coldOf p.count).toUInt64 else 0
      info := (p.count.toUInt64 <<< 16) ||| (p.version.toUInt64 <<< 8) ||| (if p.native != 0 then 1 else 0)
    let grew := if h : k < fill.size then fill[k] != now else false
    calls := addAt calls k 1
    units := addAt units k own
    if grew then
      cold := addAt cold k share
    else
      hot := addAt hot k share
    fill := if h : k < fill.size then fill.set k now h else fill
    about := if h : k < about.size then about.set k info h else about
  return ⟨keys, slots, calls, units, hot, cold, fill, about, txs + 1, total0 + ns⟩

/-- `u` as bytes: the transactions and nanoseconds, then for each program its address and six numbers. -/
def Usage.bytes (u : Usage) : ByteArray := Id.run do
  let mut b := Wire.putU64 (Wire.putU64 (ByteArray.emptyWithCapacity (16 + 80 * u.keys.size)) u.txs) u.ns
  for hk : k in [0:u.keys.size] do
    b := b ++ u.keys[k]
    for a in #[u.calls, u.units, u.hot, u.cold, u.fill, u.about] do
      b := Wire.putU64 b (valueAt a k)
  return b

/-- `u` with another worker's (`Usage.bytes`) added. -/
def Usage.merge (u : Usage) (b : ByteArray) : Usage := Id.run do
  let ⟨keys0, slots0, calls0, units0, hot0, cold0, fill0, about0, txs, ns⟩ := u
  let mut keys := keys0
  let mut slots := slots0
  let mut calls := calls0
  let mut units := units0
  let mut hot := hot0
  let mut cold := cold0
  let mut fill := fill0
  let mut about := about0
  for r in [0:(b.size - min b.size 16) / 80] do
    let o := 16 + 80 * r
    let key := b.extract o (o + 32)
    let (place, found) := usageAt slots keys key
    if found == keys.size && keys.size < 12000 then
      slots := if h : place < slots.size then slots.set place (keys.size + 1) h else slots
      keys := keys.push key
      calls := calls.push 0
      units := units.push 0
      hot := hot.push 0
      cold := cold.push 0
      fill := fill.push 0
      about := about.push 0
    calls := addAt calls found (Wire.u64 b (o + 32))
    units := addAt units found (Wire.u64 b (o + 40))
    hot := addAt hot found (Wire.u64 b (o + 48))
    cold := addAt cold found (Wire.u64 b (o + 56))
    fill := if h : found < fill.size then fill.set found (max fill[found] (Wire.u64 b (o + 64))) h else fill
    about := if h : found < about.size then about.set found (max about[found] (Wire.u64 b (o + 72))) h else about
  return ⟨keys, slots, calls, units, hot, cold, fill, about, txs + Wire.u64 b 0, ns + Wire.u64 b 8⟩

/-- Where a worker's `mem` line goes, beside its usage file (`programs-N.bin`: `programs-N.mem`). -/
def memFileOf (usageFile : String) : String :=
  let b := usageFile.toUTF8
  if b.size >= 4 && b.extract (b.size - 4) b.size == ".bin".toUTF8 then String.fromUTF8! (b.extract 0 (b.size - 4)) ++ ".mem"
  else usageFile ++ ".mem"

/-- A worker's `mem` line: what its allocator holds (`Alloc.line`), and the programs it has registered: how many, the
bytes of their files and of the instructions read from them (`Sbpf.Program.elf`, `code`, `syscalls`, `calls`), and of
the machine code they hold (`Jit.held`, memory of its own: not the allocator's). -/
def memLine (m : Sbpf.Machine) : IO String := do
  let started ← Sys.nowUs
  let alloc ← Alloc.line 65536
  let mut bytes : UInt64 := 0
  let mut code : UInt64 := 0
  for p in m.programs do
    bytes := bytes + p.elf.size.toUInt64 + 8 * (p.code.size.toUInt64 + p.syscalls.size.toUInt64 + p.calls.size.toUInt64)
    if p.native != 0 then
      code := code + Jit.held (p.native - Jit.entryAt.toUInt64) p.count
  return s!"{alloc}; programs {m.programs.size} registered, {bytes / 1048576} MB of files and instructions, {code / 1048576} MB of machine code · {(← Sys.nowUs) - started} us"

/-- With `replay --shared-code`, the `mem` line of the machine code the processes share (`Sbpf.Program.translatedAs`):
the memory its file holds (its blocks, as the system counts them), the bytes of runs made in shared stretches against
what new programs may still share (`Jit.sharedMostOf`), whether that is reached (then each process makes the code of
programs it meets first for itself, and only those already shared go on growing), and how many programs' code is
shared. "" without it. `_for` keeps the reading where it is made. -/
def sharedCodeLine (_for : UInt64) : IO String := do
  let dir := Fast.codeShared _for
  if dir == 0 then
    return ""
  let write ← Mem.load64 (Rt.codeArena + 8)
  let fd ← Mem.load64 write
  let st := Sys.scratch 144
  let r ← Sys.syscall 5 fd (Unsafe.addr st + 24) 0 0 0 0
  let held ← if Sys.isErr r then pure (0 : UInt64) else Mem.load64 (Unsafe.addr st + 24 + 64)
  let made := Fast.codeRead dir
  let most := Jit.sharedMostOf dir
  let mut programs : UInt64 := 0
  for i in [1:Jit.sharedEntries.toNat] do
    if Fast.codeRead (dir + 64 * i.toUInt64 + 16) != 0 then
      programs := programs + 1
  return s!"shared machine code: {held * 512 / 1048576} MB in its memory file, {made / 1048576} MB of runs made of {most / 1048576} MB new programs may bring{if made >= most then " (reached: programs met since have code of their own in each process)" else ""}; {programs} programs' code shared"

/-- The workers' `mem` lines (`memLine`, in `memFileOf` each usage file), as they last wrote them ("no sample yet"
for one that has not: the executor removes an earlier process's before it starts the workers). -/
def memLines (files : Array String) : IO (Array String) := do
  let mut out : Array String := Array.emptyWithCapacity files.size
  for f in files do
    let b ← Sys.readFile (memFileOf f) 65536
    out := out.push (if b.size == 0 then "no sample yet" else String.fromUTF8! b)
  return out

/-- The workers' files added up, as JSON: the `most` programs that took the most time, most first. -/
def usageJson (files : Array String) (since now : UInt64) (most : Nat) : IO String := do
  let mut u := Usage.empty
  for f in files do
    u := u.merge (← Sys.readFile f 0x4000000)
  let mut taken : Array Bool := Array.replicate u.keys.size false
  let mut out := "{\"about\": \"Where the executor's workers spent their time running transactions, by program, since `since` " ++
    "(Unix seconds). A transaction's time is split among the programs it ran by their own compute units (less those of the " ++
    "programs they called). cold: time in transactions in which the program's x86-64 code grew (its runs are translated " ++
    "as they first run); hot: all it ran had been translated before. compiled false: it is interpreted.\",\n" ++
    s!" \"since\": {since / 1000}, \"updated\": {now / 1000}, \"transactions\": {u.txs}, \"us\": {u.ns / 1000},\n \"programs\": ["
  for n in [0:min most u.keys.size] do
    let mut best := u.keys.size
    let mut bestNs : UInt64 := 0
    for hk : k in [0:u.keys.size] do
      let t := valueAt u.hot k + valueAt u.cold k
      if !(if h : k < taken.size then taken[k] else true) && (best == u.keys.size || t > bestNs) then
        best := k
        bestNs := t
    if h : best < u.keys.size then
      taken := if h2 : best < taken.size then taken.set best true h2 else taken
      let units := valueAt u.units best
      let about := valueAt u.about best
      out := out ++ s!"{if n == 0 then "" else ","}\n  \{\"program\": \"{Base58.encode u.keys[best]}\", \"us\": {bestNs / 1000}, " ++
        s!"\"hot_us\": {valueAt u.hot best / 1000}, \"cold_us\": {valueAt u.cold best / 1000}, \"calls\": {valueAt u.calls best}, \"cu\": {units}, " ++
        s!"\"ns_per_cu\": {if units == 0 then 0 else bestNs / units}, \"compiled\": {about &&& 1 == 1}, \"sbpf\": {(about >>> 8) &&& 0xFF}, " ++
        s!"\"instructions\": {about >>> 16}, \"machine_code_bytes\": {valueAt u.fill best}}"
  -- (and each worker's memory, as its `mem` line last said: `memLine`)
  let mut memory := ""
  for line in ← memLines files do
    memory := memory ++ s!"{if memory == "" then "" else ","}\n  {Json.quote line}"
  return out ++ "\n ],\n \"memory\": [" ++ memory ++ "\n ]}\n"

/-- How a worker waits for its next message by default: it looks `spinTries` times, as fast as it can, and
then sleeps (a few milliseconds of a core after every message). -/
def spinTries : Nat := 2000000

/-- `spinUs` that keeps the default way of waiting (`spinTries`) rather than looking for so many microseconds. -/
def spinDefault : UInt64 := 0xFFFFFFFFFFFFFFFF

/-- `m` without the programs registered at `drop`, and without any registration a later one of the same address
hides (`Sbpf.Machine.find` finds the latest): their machine code is given back (`Jit.empty`). What is left is
found as before, so it runs as before; one forgotten is registered again from its code when next sent it. -/
def dropPrograms (m : Sbpf.Machine) (drop : Array ByteArray) : Sbpf.Machine := Id.run do
  let fresh : Array UInt64 := Array.replicate 64 0
  let mut out : Sbpf.Machine := { m with ids := Array.emptyWithCapacity m.ids.size, programs := Array.emptyWithCapacity m.ids.size, index := fresh }
  let mut given : UInt64 := 0
  for hi : i in [0:m.ids.size] do
    let id := m.ids[i]
    if h : i < m.programs.size then
      let p := m.programs[i]
      let mut dropped := m.find id != i
      for key in drop do
        if key == id then
          dropped := true
      if dropped then
        if p.native != 0 && Jit.empty (p.native - Jit.entryAt.toUInt64) p.count then
          given := given + 1
      else
        out := out.add id p
  -- (`given` is looked at, so that what gives the code back is done)
  return if given == 0xFFFFFFFFFFFFFFFF then m else out

/-- A worker: takes a block's settings and transactions to run, until the executor ends. Every 30 s it writes
where its time went (`Usage`) to `usageFile`. Between messages it waits as `spinUs` says: `spinDefault`, it
looks `spinTries` times and then sleeps; else it looks for that many microseconds, then sleeps
(`Ipc.Ring.waitPop`: a worker that sleeps leaves its core to others, and is woken by the executor's next
message to it). With `recordFile` (not ""), a program whose version that file records as having passed the
verifier is registered without verifying it again, and each that passes here is added to it (`Verified`).
It starts with the programs `start` holds (`--warm-programs-fork`: the executor's, registered before it was
started, their memory shared with it until either changes it). With `ahead` (`--warm-code`), whenever no message waits it
takes a step of checking those of its programs `ahead` names, one at a time, and translating their runs, four at
a time (`WarmCode.stepAhead`): as it starts, and in the gaps between its work, until all are done. -/
def workerAhead (start : Sbpf.Machine) (ask hear : Ipc.Ring) (usageFile : String) (spinUs : UInt64) (native : UInt64)
    (recordFile : String) (aheadEntries : Array WarmCode.Entry) (ahead : Array Nat) : IO Unit := do
  let mut usage := Usage.empty
  let mut written ← Sys.nowUs
  -- (whether a usage or `mem` file could not be written: said once, the worker going on)
  let mut unwritten := false
  let mut machine := start
  let mut heldKeys : Array ByteArray := Array.emptyWithCapacity 64
  let mut held : Array Sbpf.Account := Array.emptyWithCapacity 64
  -- (the accounts held for the block, `cachePlace`)
  let mut slots : Array Nat := Array.replicate 65536 0
  let mut holding : Array Sbpf.Account := Array.emptyWithCapacity 4096
  -- (when it last sent an answer, and how long it worked after that before it looked for the next message:
  -- told with the next answer, `withTimes`)
  let mut answered : UInt64 := 0
  let mut after : UInt64 := 0
  -- (with a record of the versions that passed the verifier: it, and the file to add to, appended to)
  let mut record ← if recordFile != "" then Verified.load recordFile else pure Verified.Record.empty
  let recordFd0 ← if recordFile != "" then Sys.openFile recordFile 0x441 else pure 0
  let recordFd := if Sys.isErr recordFd0 then 0 else recordFd0
  -- (`ahead`: which of its programs, and which of its runs, is next)
  -- (`ahead`: which entry is next, which of its runs, and how many are checked: `WarmCode.stepAhead`)
  let mut aheadAt := 0
  let mut runAt := 0
  let mut readyAt := 0
  let mut aheadOn := ahead.size != 0
  repeat
    if aheadOn && (← ask.isEmpty) then
      let (m2, k, j, r) ← WarmCode.stepAhead machine aheadEntries ahead aheadAt runAt readyAt 4
      machine := m2
      aheadAt := k
      runAt := j
      readyAt := r
      aheadOn := k < ahead.size
      continue
    let quick ← if spinUs == spinDefault then spinPop ask spinTries else pure none
    let got ← if quick.isSome then pure quick else if spinUs == spinDefault then ask.recv 1000 else ask.waitPop spinUs 1000
    match got with
    | none => pure ()
    | some m =>
      let began ← Sys.nowUs
      let b := m.data
      let kind := Wire.u8 b 0
      if kind == 1 then
        machine := (withBlock machine b).trim codeBudget (Wire.u64 b 1)
        slots := Array.replicate 65536 0
        holding := Array.emptyWithCapacity 4096
      else if kind == 4 then
        let mut inputs : Array ByteArray := Array.emptyWithCapacity 256
        let mut o : UInt64 := 5
        for _ in [0:(Wire.u32 b 1).toNat] do
          let (x, next) := bytesAt b o
          o := next
          inputs := inputs.push x
        send hear (hashes inputs 0 inputs.size native)
      else if kind == 5 then
        -- (programs to register before the first block, `registerMessage`: as those sent with a transaction are)
        let count := (Wire.u32 b 1).toNat
        let mut o : UInt64 := 5
        let mut accounts : Array Sbpf.Account := Array.emptyWithCapacity count
        for _ in [0:count] do
          let (a, next) := accountAt b o
          o := next
          accounts := accounts.push a
        let registers := (Wire.u32 b o.toNat).toNat
        let mut again : Array ByteArray := Array.emptyWithCapacity registers
        for k in [0:registers] do
          again := again.push (b.extract (o + 4 + 32 * k.toUInt64).toNat (o + 36 + 32 * k.toUInt64).toNat)
        let bank0 : Bank.Bank := ⟨machine, accounts, ByteArray.empty, machine.lamportsPerSignature⟩
        if recordFd != 0 then
          let (bk, passed) := bank0.withProgramsRecorded again true record
          machine := bk.machine
          for id in passed do
            record := record.add id
            let _ ← Sys.write recordFd (Verified.entry id)
        else
          machine := (bank0.withPrograms again true).machine
        send hear (ByteArray.empty.push 5)
      else if kind == 3 then
        if Wire.u8 b 1 == 1 then
          machine := forgetPrograms machine
          heldKeys := Array.emptyWithCapacity 64
          held := Array.emptyWithCapacity 64
        let (raw, o1) := bytesAt b 2
        let (blockhash, o2) := bytesAt b o1
        let (accounts, keys, kept, o, missing) := accountsOf b o2 heldKeys held slots holding
        heldKeys := keys
        held := kept
        let registers := (Wire.u32 b o.toNat).toNat
        let mut again : Array ByteArray := Array.emptyWithCapacity registers
        for k in [0:registers] do
          again := again.push (b.extract (o + 4 + 32 * k.toUInt64).toNat (o + 36 + 32 * k.toUInt64).toNat)
        -- (the programs to forget first: `Worker.request`)
        let od := o + 4 + 32 * registers.toUInt64
        let drops := (Wire.u32 b od.toNat).toNat
        if drops != 0 then
          let mut drop : Array ByteArray := Array.emptyWithCapacity drops
          for k in [0:drops] do
            drop := drop.push (b.extract (od + 4 + 32 * k.toUInt64).toNat (od + 36 + 32 * k.toUInt64).toNat)
          machine := dropPrograms machine drop
        if missing then
          -- (an account it was to hold is not here: the executor is told, and nothing is run. The programs sent
          -- with it are not registered, and whatever it held of them is forgotten, as the executor then takes
          -- it: `Worker.unregister`)
          if again.size != 0 then
            machine := dropPrograms machine again
          send hear (ByteArray.empty.push 2)
        else
          let started ← Sys.nowUs
          let tx := (Tx.parseAt raw 0).1
          let bank0 : Bank.Bank := ⟨machine, accounts, blockhash, machine.lamportsPerSignature⟩
          let mut bank := bank0
          if recordFd != 0 && again.size != 0 then
            let (b, passed) := bank0.withProgramsRecorded again true record
            bank := b
            for id in passed do
              record := record.add id
              let _ ← Sys.write recordFd (Verified.entry id)
          else
            bank := bank0.withPrograms again true
          -- (what registering its programs took, and the machine code of those it runs before and after: `Loads`)
          let registered ← clockAfter bank.machine.ids.size
          let loads := registeredIn machine.ids.size bank.machine (if registered >= started then registered - started else 0)
          let before := codeHeld bank.machine accounts
          let _ ← clockAfter before.size
          let receipt := bank.process tx false
          machine := { receipt.bank.machine with clock := machine.clock }
          -- (with how long it took, from the message to the answer: `tookOf`; and when it was busy: `timesOf`)
          let reply := answer receipt accounts
          let ran ← Sys.nowUs
          let took := if ran >= began then ran - began else 0
          send hear (withTimes (withLoads reply (loads.grown accounts before (codeHeld machine accounts) took)) after answered began took)
          let done ← Sys.nowUs
          usage := usage.add receipt.frames machine (1000 * (done - started))
          if done - written >= 30000000 then
            written := done
            let usageOk ← Sys.writeFileAtomic usageFile usage.bytes
            let memOk ← Sys.writeFileAtomic (memFileOf usageFile) (← memLine machine).toUTF8
            if !(usageOk && memOk) && !unwritten then
              unwritten := true
              IO.eprintln s!"leansol replay: a worker cannot write {if usageOk then memFileOf usageFile else usageFile}: its time by program and its mem line are not reported (said once)"
          -- (each of its accounts is held for the block as it leaves it)
          for hk : k in [0:accounts.size] do
            let a := accounts[k]
            let found := findNear receipt.bank.accounts a.key k
            let now := if h : found < receipt.bank.accounts.size then receipt.bank.accounts[found] else absent a.key
            let (s2, h2) := cachePut slots holding now
            slots := s2
            holding := h2
          let free ← Sys.nowUs
          answered := done
          after := if free >= done then free - done else 0

/-- `workerAhead` with nothing to translate ahead. -/
def workerFrom (start : Sbpf.Machine) (ask hear : Ipc.Ring) (usageFile : String) (spinUs : UInt64) (native : UInt64)
    (recordFile : String) : IO Unit :=
  workerAhead start ask hear usageFile spinUs native recordFile #[] #[]

/-- `workerFrom`, starting with no programs. -/
def worker (ask hear : Ipc.Ring) (usageFile : String) (spinUs : UInt64) (native : UInt64) (recordFile : String) : IO Unit :=
  workerFrom (Sbpf.Machine.create ⟨0, 0, 0, 0, 0⟩ 200000) ask hear usageFile spinUs native recordFile

-- ------------------------------------------------------------------------- the order

/-- Where address word `k` is in an open-addressed table of such words (0: an empty place), or the empty
place it would go. -/
def slotOf (keys : Array UInt64) (k : UInt64) : Nat := Id.run do
  let mask := keys.size - 1
  let mut i := (k * (0x9E3779B97F4A7C15 : UInt64) >>> 20).toNat &&& mask
  for _ in [0:keys.size] do
    let e := if h : i < keys.size then keys[i] else 0
    if e == k || e == 0 then
      return i
    i := (i + 1) &&& mask
  return i

/-- `plan` under way (`Planning.more` a few transactions at a time, so that the executor can work it out
between answers): the tables it keeps, and the first `next` transactions of `uses` planned. -/
structure Planning where
  uses : Array (Array (ByteArray × Bool))
  keys : Array UInt64
  writer : Array UInt64
  readers : Array (Array Nat)
  firsts : Array ByteArray
  out : Array (Array Nat)
  places : Array (Array Nat)
  stamp : Array UInt64
  next : Nat

/-- `plan` of `uses`, nothing planned yet. Its tables have room for twice as many accounts as `uses` names, a
power of two of at least 64 places (a block with few transactions, or none, makes small ones: they are made for
every block). Where an account is placed tells it apart from the others, and nothing more. -/
def Planning.start (uses : Array (Array (ByteArray × Bool))) : Planning := Id.run do
  let mut total : UInt64 := 0
  for u in uses do
    total := total + u.size.toUInt64
  let mut cap : UInt64 := 64
  while cap < 2 * total + 2 do
    cap := 2 * cap
  return ⟨uses, Array.replicate cap.toNat 0, Array.replicate cap.toNat 0, Array.replicate cap.toNat (Array.emptyWithCapacity 0),
    Array.replicate cap.toNat ByteArray.empty, Array.emptyWithCapacity uses.size, Array.emptyWithCapacity uses.size,
    Array.replicate uses.size 0, 0⟩

/-- `p` with up to `count` transactions more planned. -/
def Planning.more (p : Planning) (count : Nat) : Planning := Id.run do
  -- (flat arrays, each held here alone, so that setting a place does not copy them)
  let ⟨uses, keys0, writer0, readers0, firsts0, out0, places0, stamp0, next⟩ := p
  let mut keys := keys0
  let mut writer := writer0
  let mut readers := readers0
  let mut firsts := firsts0
  let mut out := out0
  let mut places := places0
  -- (for each transaction, the last that found it among what it waits for, one more: each is entered once)
  let mut stamp := stamp0
  let stop := min uses.size (next + count)
  for h : i in [next:stop] do
    have hi : i < uses.size := Nat.lt_of_lt_of_le h.upper (Nat.min_le_left _ _)
    let mut deps : Array Nat := Array.emptyWithCapacity 4
    let mark := i.toUInt64 + 1
    -- (what it waits for is read before it is entered: an account named twice must not make it wait for itself.
    -- An address not seen before takes its place now, as it would when entered, in the order named; nothing has
    -- written or read it yet)
    let mut mine : Array Nat := Array.emptyWithCapacity uses[i].size
    for use in uses[i] do
      let k := Wire.u64 use.1 0 ||| 1
      let at_ := slotOf keys k
      mine := mine.push at_
      if h : at_ < keys.size ∧ at_ < firsts.size then
        if keys[at_] == 0 then
          keys := keys.set at_ k h.1
          firsts := firsts.set at_ use.1 h.2
      if h : at_ < writer.size ∧ at_ < readers.size then
        let w := writer[at_]'h.1
        if use.2 then
          for d in readers[at_]'h.2 do
            if hs : d < stamp.size then
              if stamp[d] != mark then
                stamp := stamp.set d mark hs
                deps := deps.push d
        if w != 0 then
          let d := (w - 1).toNat
          if hs : d < stamp.size then
            if stamp[d] != mark then
              stamp := stamp.set d mark hs
              deps := deps.push d
    for hj : j in [0:uses[i].size] do
      let writes := uses[i][j].2
      let at_ := if hm : j < mine.size then mine[j] else writer.size
      if h : at_ < writer.size ∧ at_ < readers.size then
        if writes then
          writer := writer.set at_ (i.toUInt64 + 1) h.1
          readers := readers.set at_ (Array.emptyWithCapacity 0) h.2
        else
          -- (taken out before it grows, or the push would copy it: it is in `readers` too)
          let list := readers[at_]'h.2
          readers := readers.set at_ (Array.emptyWithCapacity 0) h.2
          if h2 : at_ < readers.size then
            readers := readers.set at_ (list.push i) h2
    out := out.push deps
    places := places.push mine
  return ⟨uses, keys, writer, readers, firsts, out, places, stamp, stop⟩

/-- Whether every transaction is planned. -/
def Planning.done (p : Planning) : Bool := p.next >= p.uses.size

/-- What `plan` gives, once every transaction is planned (`Planning.done`). -/
def Planning.result (p : Planning) : Array (Array Nat) × Array (Array Nat) × Array ByteArray × Array UInt64 :=
  (p.out, p.places, p.firsts, p.writer)

/-- For each transaction of a block, given its accounts (address, and whether it may write it), the earlier
transactions it must wait for: the last to write an account it uses, and if it writes one, those that read
it since. Accounts are told apart by the first eight bytes of their addresses (two that share them count as
one, which can only make a transaction wait for more than it must). Also the place of each account in the
table it keeps, the address first entered at each place, and at each place one more than the last transaction
that may write it (0: none). -/
def plan (uses : Array (Array (ByteArray × Bool))) : Array (Array Nat) × Array (Array Nat) × Array ByteArray × Array UInt64 :=
  ((Planning.start uses).more uses.size).result

/-- From what each transaction waits for (`plan`): how many each waits for, whom each frees once kept, and those
free to go at once (in order). -/
def order (deps : Array (Array Nat)) : Array Nat × Array (Array Nat) × Array Nat := Id.run do
  let mut waits : Array Nat := Array.emptyWithCapacity deps.size
  let mut unlocks : Array (Array Nat) := Array.replicate deps.size (Array.emptyWithCapacity 0)
  let mut free : Array Nat := Array.emptyWithCapacity 64
  for hi : i in [0:deps.size] do
    waits := waits.push deps[i].size
    if deps[i].size == 0 then
      free := free.push i
    for d in deps[i] do
      if hd : d < unlocks.size then
        let list := unlocks[d]
        unlocks := unlocks.set d (Array.emptyWithCapacity 0) hd
        if hd2 : d < unlocks.size then
          unlocks := unlocks.set d (list.push i) hd2
  return (waits, unlocks, free)

/-- `xs` without its element at `k`. -/
def removeAt (xs : Array Nat) (k : Nat) : Array Nat := Id.run do
  let mut out : Array Nat := Array.emptyWithCapacity xs.size
  for hi : i in [0:xs.size] do
    if i != k then
      out := out.push xs[i]
  return out

/-- `xs` (in order) with `x` put in its place. -/
def insertSorted (xs : Array Nat) (x : Nat) : Array Nat := Id.run do
  let mut out : Array Nat := Array.emptyWithCapacity (xs.size + 1)
  let mut placed := false
  for y in xs do
    if !placed && x < y then
      out := out.push x
      placed := true
    out := out.push y
  if !placed then
    out := out.push x
  return out

/-- `chained` (for each worker, those that may follow what it has in hand) with each of `waiting` not sent yet
that may now follow on a worker (`follows`) among that worker's. -/
def offer (chained0 : Array (Array Nat)) (waiting : Array Nat) (deps : Array (Array Nat)) (onWorker : Array Nat)
    (writesTable : Array Bool) : Array (Array Nat) := Id.run do
  let mut chained := chained0
  for v in waiting do
    if (if ho : v < onWorker.size then onWorker[v] else 0) == idle then
      let f := follows (if hd : v < deps.size then deps[v] else Array.emptyWithCapacity 0) onWorker writesTable
      if hc : f < chained.size then
        chained := chained.set f (insertSorted chained[f] v) hc
  return chained

/-- Once transaction `u` went to worker `wi`: where each is (`onWorker`), who holds what (`noteHolders`), and those
that wait for it that may follow it there (`offer`). -/
def tookIt (onWorker0 : Array Nat) (holders0 : Array UInt64) (chained0 : Array (Array Nat)) (u wi : Nat) (mine : Array Nat)
    (owns : Array Bool) (uses : Array (ByteArray × Bool)) (aligned : Bool) (unlocks deps : Array (Array Nat))
    (writesTable : Array Bool) : Array Nat × Array UInt64 × Array (Array Nat) :=
  let onWorker := if h : u < onWorker0.size then onWorker0.set u wi h else onWorker0
  let holders := noteHolders holders0 mine owns uses aligned wi
  let chained := offer chained0 (if h : u < unlocks.size then unlocks[u] else Array.emptyWithCapacity 0) deps onWorker writesTable
  (onWorker, holders, chained)

-- ------------------------------------------------------------------------- whom to send to next

/-! How the executor picks what to send next, and where (`choose`), by a policy (`leansol replay --dispatch N`, the
sum of these bits; 0, the default, is how it always picked):
- `queueReady`: a transaction free to go may also wait in a worker's ring behind what it has in hand, when no
  worker is empty: to the one with the fewest in hand. A worker then has its next transaction there when it sends
  an answer, instead of waiting for the executor to take the answer in and send it one;
- `byChain`: those free to go go longest chain first (`chainLengths`: the most transactions that wait one on
  another from it), not first in the block first;
- `deeper`: a worker may have `deepDepth` transactions in hand, not `depth`, so that a longer run of transactions
  that wait one on another may follow on it (`follows`); its rings have `deepSlots` slots;
- `behindOwn`: a transaction follows on a worker only if it waits for every one the worker has in hand
  (`waitsOn`), not behind one it does not wait for, which would hold it up for nothing; else it waits for those
  it waits for to be kept, and goes as one free to go (`chooseBy`).
None of them changes what a transaction is run on: only when and where it runs. -/

def queueReady : Nat := 1
def byChain : Nat := 2
def deeper : Nat := 4
def behindOwn : Nat := 8

/-- The most transactions a worker has in hand with `deeper`, and the slots of its rings then (one more, for the
block's message). -/
def deepDepth : Nat := 7
def deepSlots : UInt64 := 8

/-- The most transactions a worker has in hand, by policy. -/
def depthOf (policy : Nat) : Nat := if policy &&& deeper != 0 then deepDepth else depth

/-- The slots of a worker's rings, by policy. -/
def slotsOf (policy : Nat) : UInt64 := if policy &&& deeper != 0 then deepSlots else 4

/-- For each transaction, the most transactions in a run of them that wait one on another starting from it, itself
counted (`unlocks`, as `order` gives it: each frees only later ones). -/
def chainLengths (unlocks : Array (Array Nat)) : Array Nat := Id.run do
  let n := unlocks.size
  let mut lengths : Array Nat := Array.replicate n 1
  for k in [0:n] do
    let i := n - 1 - k
    let mut most := 0
    for j in (if h : i < unlocks.size then unlocks[i] else Array.emptyWithCapacity 0) do
      let l := if h : j < lengths.size then lengths[j] else 0
      if l > most then
        most := l
    if h : i < lengths.size then
      lengths := lengths.set i (most.toUInt64 + 1).toNat h
  return lengths

/-- The longest of `chainLengths` (0 for none). -/
def longestChain (lengths : Array Nat) : Nat := Id.run do
  let mut most := 0
  for l in lengths do
    if l > most then
      most := l
  return most

/-- `xs` (in order: the longest `rank` first, then the first in the block) with `x` put in its place; with no
`rank`, `insertSorted`. -/
def insertRanked (xs : Array Nat) (x : Nat) (rank : Array Nat) : Array Nat := Id.run do
  if rank.size == 0 then
    return insertSorted xs x
  let rx := if h : x < rank.size then rank[x] else 0
  let mut out : Array Nat := Array.emptyWithCapacity (xs.size + 1)
  let mut placed := false
  for y in xs do
    let ry := if h : y < rank.size then rank[y] else 0
    if !placed && (rx > ry || (rx == ry && x < y)) then
      out := out.push x
      placed := true
    out := out.push y
  if !placed then
    out := out.push x
  return out

/-- `xs` in the order `insertRanked` keeps. -/
def ranked (xs : Array Nat) (rank : Array Nat) : Array Nat := Id.run do
  if rank.size == 0 then
    return xs
  let mut out : Array Nat := Array.emptyWithCapacity xs.size
  for x in xs do
    out := insertRanked out x rank
  return out

/-- The first of `list` not sent yet (`onWorker`), and the list without it and those before it. -/
def firstIdle (list0 : Array Nat) (onWorker : Array Nat) : Nat × Array Nat := Id.run do
  let mut list := list0
  while list.size != 0 do
    let x := if hl : 0 < list.size then list[0] else 0
    list := removeAt list 0
    if (if ho : x < onWorker.size then onWorker[x] else 0) == idle then
      return (x, list)
  return (idle, list)

/-- Whether transaction `t` waits for `p`, directly or through others (`deps`, `plan`'s: each earlier in the
block). -/
def waitsOn (deps : Array (Array Nat)) (t p : Nat) : Bool := Id.run do
  -- (each pushed once at most: `t`, and those after `p`)
  let mut seen : Array Bool := Array.replicate deps.size false
  let mut todo : Array Nat := Array.emptyWithCapacity 16
  todo := todo.push t
  for _ in [0:deps.size] do
    if todo.size == 0 then
      break
    let x := if h : todo.size - 1 < todo.size then todo[todo.size - 1] else 0
    todo := todo.pop
    for d in (if h : x < deps.size then deps[x] else Array.emptyWithCapacity 0) do
      if d == p then
        return true
      if d > p && !(if h : d < seen.size then seen[d] else true) then
        seen := if h : d < seen.size then seen.set d true h else seen
        todo := todo.push d
  return false

/-- The first of `list` not sent yet (`onWorker`) that waits for every one of `inHand` (`waitsOn`), and the list
without it and those before it: those that do not are passed over, as one that may not go ahead (`mayGo`). -/
def firstBehindOwn (list0 : Array Nat) (onWorker : Array Nat) (inHand : Array Nat) (deps : Array (Array Nat)) : Nat × Array Nat := Id.run do
  let mut list := list0
  while list.size != 0 do
    let x := if hl : 0 < list.size then list[0] else 0
    list := removeAt list 0
    if (if ho : x < onWorker.size then onWorker[x] else 0) == idle then
      let mut all := true
      for q in inHand do
        if all && !waitsOn deps x q then
          all := false
      if all then
        return (x, list)
  return (idle, list)

/-- `choose`, with what each worker has in hand (`queues`) and what each transaction waits for (`deps`), for
`behindOwn` (without it they are not looked at). -/
def chooseBy (policy from_ workers : Nat) (inHand : Array Nat) (chained0 : Array (Array Nat)) (ready0 : Array Nat)
    (onWorker : Array Nat) (queues : Array (Array Nat)) (deps : Array (Array Nat)) : Nat × Nat × Array (Array Nat) × Array Nat := Id.run do
  let most := depthOf policy
  let mut chained := chained0
  let mut ready := ready0
  for wi in [from_:workers] do
    let held := if h : wi < inHand.size then inHand[wi] else most
    if held < most then
      let list0 := if hc : wi < chained.size then chained[wi] else Array.emptyWithCapacity 0
      let (u, list) := if policy &&& behindOwn != 0 && held != 0 then
          firstBehindOwn list0 onWorker (if hq : wi < queues.size then queues[wi] else Array.emptyWithCapacity 0) deps
        else firstIdle list0 onWorker
      if hc : wi < chained.size then
        chained := chained.set wi list hc
      if u != idle then
        return (wi, u, chained, ready)
      if held == 0 then
        let (v, rest) := firstIdle ready onWorker
        ready := rest
        if v != idle then
          return (wi, v, chained, ready)
  if policy &&& queueReady != 0 && ready.size != 0 then
    let mut best := idle
    let mut fewest := most
    for wi in [0:workers] do
      let held := if h : wi < inHand.size then inHand[wi] else most
      if held < fewest then
        best := wi
        fewest := held
    if best != idle then
      let (v, rest) := firstIdle ready onWorker
      ready := rest
      if v != idle then
        return (best, v, chained, ready)
  return (idle, idle, chained, ready)

/-- What to send next under `policy`, looking at the workers from `from_` on (of the first `workers`, with
`inHand` transactions in hand each): to the first that has fewer than its most in hand, one that may follow what
it has (`chained`), or, if it has none in hand, the first free to go (`ready`); with `queueReady`, if no worker
took one, the first free to go to the worker with the fewest in hand, if one has room. Returns the worker and the
transaction (`idle`, `idle` for none), and `chained` and `ready` without those passed over, already sent. -/
def choose (policy from_ workers : Nat) (inHand : Array Nat) (chained0 : Array (Array Nat)) (ready0 : Array Nat)
    (onWorker : Array Nat) : Nat × Nat × Array (Array Nat) × Array Nat :=
  chooseBy policy from_ workers inHand chained0 ready0 onWorker (Array.emptyWithCapacity 0) (Array.emptyWithCapacity 0)

end Parallel
