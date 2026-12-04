import Solana.Block

/-! A saved block file, checked as `leansol block --file` checks it (`Block.checkSaved`).

The node's spool and a replay fetcher save a block without its parent: the parent's blockhash
and the root of the parent's last set of shreds are written as zeros, meaning not known. Such a
file must verify, with the tie to its parent not checked, while a file that records a parent
value that is wrong must still be refused. A refused block is still reported with its slot.

The block is `tests/blocks/mainnet-474319150.block`, with its parent values zeroed or changed. -/

def zeros : ByteArray := Block.notRecorded

/-- The file with the 32 bytes at `at_` replaced. -/
def withField (file : ByteArray) (at_ : Nat) (v : ByteArray) : ByteArray :=
  file.extract 0 at_ ++ v ++ file.extract (at_ + 32) file.size

/-- `v` with its first byte changed. -/
def damaged (v : ByteArray) : ByteArray := v.set! 0 (v.get! 0 ^^^ 1)

def show_ (label : String) (file : ByteArray) : IO Unit := do
  let r := Block.checkSaved file
  IO.println s!"{label}: slot {r.slot}, {if r.error == "" then s!"valid, {r.signatures} signatures, linked to its parent: {r.linked}" else s!"INVALID: {r.error}"}"

def main : IO Unit := do
  let file ← IO.FS.readBinFile "tests/blocks/mainnet-474319150.block"
  let previous := file.extract 40 72
  let previousRoot := file.extract 72 104
  -- what counts as recorded
  IO.println s!"recorded: zeros {(Block.recorded zeros).size}, the blockhash {(Block.recorded previous).size}, a short value {(Block.recorded (previous.extract 0 31)).size}"
  show_ "as saved" file
  -- saved by the spool or a fetcher: nothing known of the parent
  show_ "parent not recorded" (withField (withField file 40 zeros) 72 zeros)
  show_ "parent root not recorded" (withField file 72 zeros)
  show_ "parent blockhash not recorded" (withField file 40 zeros)
  -- recorded and wrong: refused, with the slot still shown
  show_ "wrong parent root" (withField file 72 (damaged previousRoot))
  show_ "wrong parent root, blockhash not recorded" (withField (withField file 40 zeros) 72 (damaged previousRoot))
  show_ "wrong parent blockhash" (withField file 40 (damaged previous))
  show_ "wrong parent blockhash, root not recorded" (withField (withField file 72 zeros) 40 (damaged previous))
  -- a wrong leader: refused, the slot still shown
  show_ "wrong leader" (withField file 8 (damaged (file.extract 8 40)))
  show_ "too short" (file.extract 0 100)
