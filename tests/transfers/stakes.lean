import Solana.Snapshot
import Solana.Block
import Solana.Bank
import Sys

/-! Blocks that change stake and vote accounts, on top of a loaded store (see tests/stakes_cache.sh):

    stakes STORE OUT BLOCKS

writes OUT/SLOT.block for the BLOCKS slots after the store's. Within the first blocks, all in the store's epoch:
a vote account made and set up, its commission lowered and lamports withdrawn from it; lamports sent to the
store's validator and to its two stake accounts. (tests/snapshots/snapshot-444's store has no stake program, so
stake accounts change here only by what is sent to them; tests/stakes_cache.lean changes them in every other way.)
Every other block, and those after, transfers lamports among four accounts the first block funds (so that each
block holds transactions). Nothing is signed: replay them with `--signatures 0`. -/

def named (s : String) : ByteArray := Ed25519.publicKey (Sha256.hash s!"stakes-cache {s}".toUTF8)

def rich (i : Nat) : ByteArray := named s!"rich {i}"

def ix (program : ByteArray) (accounts : Array Tx.Key) (data : ByteArray) : Tx.Instruction := ⟨program, accounts, data⟩

def tx (payer : ByteArray) (ixs : Array Tx.Instruction) (blockhash : ByteArray) : ByteArray :=
  (Tx.sign (Tx.compile payer ixs blockhash) #[]).serialize

def transfer (from_ to : ByteArray) (lamports : UInt64) : Tx.Instruction :=
  ix Sbpf.systemProgram #[⟨from_, true, true⟩, ⟨to, false, true⟩] (Wire.putU64 (Wire.putU32 ByteArray.empty 2) lamports)

def createAccount (from_ to : ByteArray) (lamports space : UInt64) (owner : ByteArray) : Tx.Instruction :=
  ix Sbpf.systemProgram #[⟨from_, true, true⟩, ⟨to, true, true⟩]
    (Wire.putU64 (Wire.putU64 (Wire.putU32 ByteArray.empty 0) lamports) space ++ owner)

/-- The vote program's InitializeAccount: node, voter and withdrawer, commission (%). -/
def voteInit (vote node authority : ByteArray) (commission : UInt8) : Tx.Instruction :=
  ix Bank.voteProgram #[⟨vote, false, true⟩, ⟨Sbpf.rentSysvar, false, false⟩, ⟨Sbpf.clockSysvar, false, false⟩, ⟨node, true, false⟩]
    ((Wire.putU32 ByteArray.empty 0 ++ node ++ authority ++ authority).push commission)

def voteCommission (vote authority : ByteArray) (commission : UInt8) : Tx.Instruction :=
  ix Bank.voteProgram #[⟨vote, false, true⟩, ⟨authority, true, false⟩] ((Wire.putU32 ByteArray.empty 5).push commission)

def voteWithdraw (vote to authority : ByteArray) (lamports : UInt64) : Tx.Instruction :=
  ix Bank.voteProgram #[⟨vote, false, true⟩, ⟨to, false, true⟩, ⟨authority, true, false⟩] (Wire.putU64 (Wire.putU32 ByteArray.empty 3) lamports)

def number (s : String) : Nat := Id.run do
  let mut n := 0
  for c in s.toUTF8 do
    if c >= 48 && c <= 57 then
      n := 10 * n + (c - 48).toNat
  return n

def sol : UInt64 := 1000000000

def main : IO Unit := do
  let store ← Sys.arg 1
  let out ← Sys.arg 2
  let blocks := number (← Sys.arg 3)
  let manifest := Snapshot.parse (← Sys.readFile s!"{store}/manifest.bin" 0x10000000)
  if manifest.error != "" || manifest.blockhash.size != 32 || manifest.leader.size != 32 then
    IO.println s!"{store}/manifest.bin: {manifest.error}"
    Sys.exit 1
  -- (a validator of the store's stakes)
  let mut known := ByteArray.empty
  for e in manifest.epochStakes do
    for v in e.voters do
      if known.size == 0 then
        known := v.vote
  if known.size != 32 then
    IO.println s!"{store}/manifest.bin: no validators"
    Sys.exit 1
  let payer := manifest.leader
  let bh := manifest.blockhash
  let authority := named "authority"
  let node := named "node"
  let vote := named "vote"
  -- what each of the first blocks holds (the others: transfers)
  -- (two stake accounts of the store's: lamports are sent to them, as anyone may; the stake program is not in it)
  let staked0 := manifest.stakeKeys.extract 0 32
  let staked1 := manifest.stakeKeys.extract 32 64
  -- what each of the first blocks holds (the others: transfers)
  let plan : Array (Array ByteArray) := #[
    -- 1: four accounts funded; a vote account made and set up (commission 50%)
    #[tx payer #[transfer payer (rich 0) sol, transfer payer (rich 1) sol, transfer payer (rich 2) sol, transfer payer (rich 3) sol] bh,
      tx payer #[createAccount payer vote sol 3762 Bank.voteProgram, voteInit vote node authority 50] bh],
    -- 2: lamports to a stake account of the store's
    #[tx payer #[transfer payer staked0 (2 * sol + 7)] bh],
    #[],
    -- 4: lamports to the store's validator, and to the other stake account
    #[tx payer #[transfer payer known (3 * sol)] bh, tx payer #[transfer payer staked1 (sol + 3)] bh],
    #[],
    -- 6: the new validator's commission lowered
    #[tx payer #[voteCommission vote authority 10] bh],
    #[],
    -- 8: lamports withdrawn from the new validator; more to the first stake account
    #[tx payer #[voteWithdraw vote payer authority (sol / 4)] bh, tx payer #[transfer payer staked0 11] bh]]
  let seed := Sha256.hash "replay-workers leader".toUTF8
  let key := Ed25519.publicKey seed
  let zeros := Sbpf.zeros ByteArray.empty 32
  let mut parent := manifest.slot
  let mut parentId := if manifest.blockId.size == 32 then manifest.blockId else zeros
  let mut hash := manifest.blockhash
  let mut root := zeros
  for b in [1:blocks + 1] do
    let slot := manifest.slot + b.toUInt64
    let mut txs := if h : b - 1 < plan.size then plan[b - 1] else #[]
    if txs.size == 0 then
      -- (four transfers among the funded accounts, a different amount each block)
      for i in [0:4] do
        txs := txs.push (tx (rich i) #[transfer (rich i) (rich ((i + 1) % 4)) (1000 + b.toUInt64 * 10 + i.toUInt64)] bh)
    let (batch, last) := Block.entries hash #[txs]
    let footer := Block.footer zeros (1800000000000000000 + 400000000 * slot) "stakes-cache".toUTF8 ((ByteArray.empty.push 0 |>.push 0).push 0)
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
  IO.println s!"{blocks} blocks after slot {manifest.slot}, the store's validator {Base58.encode known}"
