import Solana.Snapshot
import Solana.Block
import Solana.Bank
import Sys

/-! Blocks with a fast leader handover on top of a loaded store (see tests/replay_handover.sh):

    handover STORE OUT

writes OUT/SLOT.block for the four slots after the store's (444: 445 to 448): the first funds two accounts,
the next two each move lamports between them, and the last (448, the first slot of a window) names 447 as its
parent in its shreds, and in its header another block of 447 (one that does not exist), then switches to the
real 447 with an `UpdateParent` marker: the parent the state is at, so that replay, which goes along one chain,
comes to execute it. What comes before the marker sends 7 lamports; what comes after, 5. Nothing is signed. -/

def account (i : Nat) : ByteArray := Ed25519.publicKey (Sha256.hash s!"replay-handover {i}".toUTF8)

def transfer (from_ to : ByteArray) (lamports : UInt64) (blockhash : ByteArray) : ByteArray :=
  let ix : Tx.Instruction := ⟨Sbpf.systemProgram, #[⟨from_, true, true⟩, ⟨to, false, true⟩],
    Wire.putU64 (Wire.putU32 ByteArray.empty 2) lamports⟩
  (Tx.sign (Tx.compile from_ #[ix] blockhash) #[]).serialize

def dataOf (shreds : Array ByteArray) : Array ByteArray := Id.run do
  let mut out : Array ByteArray := Array.emptyWithCapacity shreds.size
  for s in shreds do
    if (Shred.parse s).isData then
      out := out.push s
  return out

def write (out : String) (slot : UInt64) (key : ByteArray) (data : Array ByteArray) : IO Unit := do
  let zeros := Sbpf.zeros ByteArray.empty 32
  let mut file := "LSBLOCK1".toUTF8 ++ key ++ zeros ++ zeros
  for s in data do
    file := file ++ s
  if !(← Sys.writeFileAtomic s!"{out}/{slot}.block" file) then
    IO.println s!"cannot write {out}/{slot}.block"
    Sys.exit 1

def footer (slot : UInt64) : ByteArray :=
  Block.footer (Sbpf.zeros ByteArray.empty 32) (1800000000000000000 + 400000000 * slot) "replay-handover".toUTF8
    ((ByteArray.empty.push 0 |>.push 0).push 0)

def main : IO Unit := do
  let store ← Sys.arg 1
  let out ← Sys.arg 2
  let manifest := Snapshot.parse (← Sys.readFile s!"{store}/manifest.bin" 0x10000000)
  if manifest.error != "" || manifest.blockhash.size != 32 || manifest.leader.size != 32 then
    IO.println s!"{store}/manifest.bin: {manifest.error}"
    Sys.exit 1
  let seed := Sha256.hash "replay-handover leader".toUTF8
  let key := Ed25519.publicKey seed
  let zeros := Sbpf.zeros ByteArray.empty 32
  let bh := manifest.blockhash
  let mut parent := manifest.slot
  let mut parentId := if manifest.blockId.size == 32 then manifest.blockId else zeros
  let mut hash := bh
  let mut root := zeros
  for b in [1:4] do
    let slot := manifest.slot + b.toUInt64
    let txs : Array ByteArray := if b == 1 then
        #[transfer manifest.leader (account 0) 1000000000 bh, transfer manifest.leader (account 1) 1000000000 bh]
      else #[transfer (account 0) (account 1) (100 * b.toUInt64) bh]
    let (batch, last) := Block.entries hash #[txs]
    let (shreds, blockhash) := Block.make seed key slot parent 1 root last #[Block.header parent parentId, batch, footer slot]
    let data := dataOf shreds
    write out slot key data
    parentId := Block.id data parent parentId
    root := if h : 0 < data.size then Block.rootOf data[data.size - 1] else zeros
    hash := blockhash
    parent := slot
  -- 448: on another block of 447 in its header, then on 447 itself from the marker on
  let slot := manifest.slot + 4
  let (head, _) := Block.entries hash #[#[transfer (account 0) (account 1) 7 bh]]
  let (post, last) := Block.entries hash #[#[transfer (account 0) (account 1) 5 bh]]
  let (shreds, _) := Block.make seed key slot parent 1 root last
    #[Block.header parent (Sha256.hash "another block of the slot".toUTF8), head, Block.updateParent parent parentId, post, footer slot]
  write out slot key (dataOf shreds)
  IO.println s!"4 blocks after slot {manifest.slot}, the last switching to {parent} from another block of that slot"
