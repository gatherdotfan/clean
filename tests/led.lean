import Solana.Leader

/-! The record of the last slot this node led (`STATE/replay/led.bin`), as the executor reads it when it starts
with `--identity` (`Leader.ledOf`). No file means no slot was led. Anything else that is not a slot stops it.
Before, any error reading the file, or a file of another size, gave 0, and the node could lead a slot it had
led already: two blocks for one slot. -/

def say (r : String × UInt64) : String :=
  if r.1 == "" then s!"leads after slot {r.2}" else s!"REFUSES: {r.1}"

def main : IO Unit := do
  let slot : UInt64 := 475632540
  let file := Wire.putU64 ByteArray.empty slot
  IO.println s!"no file (ENOENT): {say (Leader.ledOf 2 ByteArray.empty)}"
  IO.println s!"the record: {say (Leader.ledOf 0 file)}"
  IO.println s!"a directory (EISDIR): {say (Leader.ledOf 21 ByteArray.empty)}"
  IO.println s!"no permission (EACCES): {say (Leader.ledOf 13 ByteArray.empty)}"
  IO.println s!"an I/O error (EIO): {say (Leader.ledOf 5 ByteArray.empty)}"
  IO.println s!"too many files open (EMFILE): {say (Leader.ledOf 24 ByteArray.empty)}"
  IO.println s!"a path through a file (ENOTDIR): {say (Leader.ledOf 20 ByteArray.empty)}"
  IO.println s!"an empty file: {say (Leader.ledOf 0 ByteArray.empty)}"
  IO.println s!"cut short: {say (Leader.ledOf 0 (file.extract 0 7))}"
  IO.println s!"longer than a slot: {say (Leader.ledOf 0 (file.push 0))}"
