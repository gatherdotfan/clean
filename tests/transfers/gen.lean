import Solana.Snapshot
import Solana.Block
import Solana.Bank
import Solana.EpochSchedule
import Sys

/-! Blocks of transfers on top of a loaded store (see tests/replay_workers.sh, tests/replay_save_order.sh):

    gen STORE OUT BLOCKS TRANSACTIONS [FRESH [RECENT [FOOTERS [STAKES]]]]

writes OUT/SLOT.block for the BLOCKS slots after the store's, the first funding the accounts, each of the
others with TRANSACTIONS transfers among them; with FRESH (0: none), every FRESHth of those instead makes a new
account (1,000,000 lamports to an address no block names before). Nothing is signed. The transactions name the
snapshot's blockhash, which a block more than 150 after it no longer takes: with RECENT 1, each names its block's
parent's instead, for as many blocks as wanted (tests/crash_points.py). Each footer states a bank hash of zeros;
with FOOTERS, a file of 32 bytes for each block in order, that bank hash instead (as `replay --live` checks it);
`-`: none. With STAKES 1, the blocks around each epoch's turn after the store's (from 4 slots before its first
to 40 after) also make stake accounts, all paid by the store's leader (`stakeBlock`): the store's stake accounts
are sent lamports (the store has no stake program: they change only so), an account the program owns is made at
an address no block named before, and every 4th slot from the first an account the system program owns, funded 6
slots before the first, is handed to the stake program. So a list of the stake accounts met that was saved after a
turn names accounts that, at the turn, are not there yet or are not the stake program's (tests/crash_points.py's
check of a stake-keys.bin newer than its bank.bin). -/

def account (i : Nat) : ByteArray := Ed25519.publicKey (Sha256.hash s!"replay-workers {i}".toUTF8)

/-- `account i`, from those worked out once. -/
def keyAt (keys : Array ByteArray) (i : Nat) : ByteArray := if h : i < keys.size then keys[i] else account i

def transfer (from_ to : ByteArray) (lamports : UInt64) (blockhash : ByteArray) : ByteArray :=
  let ix : Tx.Instruction := ⟨Sbpf.systemProgram, #[⟨from_, true, true⟩, ⟨to, false, true⟩],
    Wire.putU64 (Wire.putU32 ByteArray.empty 2) lamports⟩
  (Tx.sign (Tx.compile from_ #[ix] blockhash) #[]).serialize

def named (s : String) : ByteArray := Ed25519.publicKey (Sha256.hash s!"crash-stakes {s}".toUTF8)

def createAccount (from_ to : ByteArray) (lamports space : UInt64) (owner : ByteArray) (blockhash : ByteArray) : ByteArray :=
  let ix : Tx.Instruction := ⟨Sbpf.systemProgram, #[⟨from_, true, true⟩, ⟨to, true, true⟩],
    Wire.putU64 (Wire.putU64 (Wire.putU32 ByteArray.empty 0) lamports) space ++ owner⟩
  (Tx.sign (Tx.compile from_ #[ix] blockhash) #[]).serialize

/-- The system program's Assign: `account` (the system program's, signing) to `owner`; its fee paid by `payer`. -/
def assign (payer account owner : ByteArray) (blockhash : ByteArray) : ByteArray :=
  let ix : Tx.Instruction := ⟨Sbpf.systemProgram, #[⟨account, true, true⟩], Wire.putU32 ByteArray.empty 1 ++ owner⟩
  (Tx.sign (Tx.compile payer #[ix] blockhash) #[]).serialize

/-- What the block of `slot` adds with STAKES (see above): `s` the epoch schedule, `first` the store's slot, `stakes`
the store's stake accounts' addresses (32 bytes each). -/
def stakeBlock (s : EpochSchedule.Schedule) (first slot : UInt64) (payer stakes blockhash : ByteArray) : Array ByteArray := Id.run do
  let mut txs : Array ByteArray := Array.emptyWithCapacity 16
  let into := s.into slot
  let length := s.length (s.epochOf slot)
  -- (6 slots before a turn: the accounts handed over after it funded, the system program's)
  if into + 6 == length then
    for k in [0:11] do
      txs := txs.push (transfer payer (named s!"assigned {slot + 6 + 4 * k.toUInt64}") 10000000 blockhash)
  let near := into + 4 >= length || (into <= 40 && slot - into > first)
  if near then
    for k in [0:stakes.size / 32] do
      txs := txs.push (transfer payer (stakes.extract (32 * k) (32 * k + 32)) (1000 + slot) blockhash)
    txs := txs.push (createAccount payer (named s!"made {slot}") 10000000 200 Bank.stakeProgram blockhash)
    if into <= 40 && into % 4 == 0 then
      txs := txs.push (assign payer (named s!"assigned {slot}") Bank.stakeProgram blockhash)
  return txs

/-- The next of a sequence of numbers (splitmix64). -/
def mix (x : UInt64) : UInt64 :=
  let z := (x ^^^ (x >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  z ^^^ (z >>> 31)

def number (s : String) : Nat := Id.run do
  let mut n := 0
  for c in s.toUTF8 do
    if c >= 48 && c <= 57 then
      n := 10 * n + (c - 48).toNat
  return n

def main : IO Unit := do
  let store ← Sys.arg 1
  let out ← Sys.arg 2
  let blocks := number (← Sys.arg 3)
  let count := number (← Sys.arg 4)
  let fresh := if (← Sys.argc) > 5 then number (← Sys.arg 5) else 0
  let argc ← Sys.argc
  let recent := if argc > 6 then number (← Sys.arg 6) == 1 else false
  let footersFile ← if argc > 7 then Sys.arg 7 else pure "-"
  let footers ← if footersFile != "-" then Sys.readFile footersFile 0x10000000 else pure ByteArray.empty
  let stakes := if argc > 8 then number (← Sys.arg 8) == 1 else false
  let manifest := Snapshot.parse (← Sys.readFile s!"{store}/manifest.bin" 0x10000000)
  if manifest.error != "" || manifest.blockhash.size != 32 || manifest.leader.size != 32 then
    IO.println s!"{store}/manifest.bin: {manifest.error}"
    Sys.exit 1
  let seed := Sha256.hash "replay-workers leader".toUTF8
  let key := Ed25519.publicKey seed
  let zeros := Sbpf.zeros ByteArray.empty 32
  let mut parent := manifest.slot
  let mut parentId := if manifest.blockId.size == 32 then manifest.blockId else zeros
  let mut hash := manifest.blockhash
  let mut root := zeros
  let schedule : EpochSchedule.Schedule := ⟨manifest.slotsPerEpoch, manifest.firstNormalEpoch, manifest.firstNormalSlot⟩
  let mut r : UInt64 := 7
  let mut sent : UInt64 := 0
  -- (the 64 accounts' addresses, worked out once)
  let mut keys : Array ByteArray := Array.emptyWithCapacity 64
  for i in [0:64] do
    keys := keys.push (account i)
  for b in [1:blocks + 1] do
    let slot := manifest.slot + b.toUInt64
    let named := if recent then hash else manifest.blockhash
    let mut txs : Array ByteArray := Array.emptyWithCapacity count
    if b == 1 then
      for i in [0:64] do
        txs := txs.push (transfer manifest.leader (keyAt keys i) 100000000 manifest.blockhash)
    else
      for _ in [0:count] do
        r := mix r
        let p := (r % 64).toNat
        r := mix r
        -- (a quarter to a busy account, the rest to any other)
        let q := if r % 4 == 0 then ((r >>> 8) % 4).toNat else ((r >>> 8) % 63).toNat
        let to := if q == p then (p + 1) % 64 else q
        sent := sent + 1
        if fresh != 0 && sent.toNat % fresh == 0 then
          txs := txs.push (transfer (keyAt keys p) (account (64 + sent.toNat)) 1000000 named)
        else
          txs := txs.push (transfer (keyAt keys p) (keyAt keys to) sent named)
    if stakes && b > 1 then
      for t in stakeBlock schedule manifest.slot slot manifest.leader manifest.stakeKeys named do
        txs := txs.push t
    let mut groups : Array (Array ByteArray) := Array.emptyWithCapacity (txs.size / 64 + 1)
    for h : k in [0:txs.size] do
      if k % 64 == 0 then
        groups := groups.push (Array.emptyWithCapacity 64)
      if hg : 0 < groups.size then
        groups := groups.set (groups.size - 1) ((groups[groups.size - 1]'(by omega)).push txs[k]) (by omega)
    let (batch, last) := Block.entries hash groups
    let stated := if footers.size >= 32 * b then footers.extract (32 * (b - 1)) (32 * b) else zeros
    let footer := Block.footer stated (1800000000000000000 + 400000000 * slot) "replay-workers".toUTF8 ((ByteArray.empty.push 0 |>.push 0).push 0)
    let (shreds, blockhash) := Block.make seed key slot parent 1 root last #[Block.header parent parentId, batch, footer]
    let mut data : Array ByteArray := Array.emptyWithCapacity shreds.size
    for s in shreds do
      if (Shred.parse s).isData then
        data := data.push s
    let mut file := "LSBLOCK1".toUTF8 ++ key ++ zeros ++ zeros
    for s in data do
      file := file ++ s
    if !(← Sys.writeFileAtomic s!"{out}/{slot}.block" file) then
      IO.println s!"cannot write {out}/{slot}.block"
      Sys.exit 1
    parentId := Block.id data parent parentId
    root := if h : 0 < data.size then Block.rootOf data[data.size - 1] else zeros
    hash := blockhash
    parent := slot
  IO.println s!"{blocks} blocks after slot {manifest.slot}"
