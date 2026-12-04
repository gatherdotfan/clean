import Solana.VoteService

/-! The record of votes as the vote service reads it back when it starts (`VoteService.recordRead`): no file
is a fresh start; anything else that does not give this identity's votes stops it. Before, any error
reading the file gave no bytes, which were taken for no record: after a restart the service forgot the
votes it had cast and could vote again in their slots. -/

open VoteService

def me : ByteArray := Sha256.hash "node 3".toUTF8

def say (r : String × ByteArray) : String :=
  if r.1 == "" then s!"starts, with {r.2.size} bytes of votes" else s!"REFUSES: {r.1}"

def main : IO Unit := do
  let r : Voter.Block := ⟨99, Sha256.hash "R".toUTF8⟩
  let st := (Voter.start r 200 1000).block ⟨100, Sha256.hash "A".toUTF8⟩ r 1010
  let saved := recordFile me st
  IO.println s!"a record of {saved.size} bytes"
  let most := 4096
  IO.println s!"no file (ENOENT): {say (recordRead me 2 ByteArray.empty most)}"
  IO.println s!"the record: {say (recordRead me 0 saved most)}"
  IO.println s!"a directory (EISDIR): {say (recordRead me 21 ByteArray.empty most)}"
  IO.println s!"no permission (EACCES): {say (recordRead me 13 ByteArray.empty most)}"
  IO.println s!"an I/O error (EIO): {say (recordRead me 5 ByteArray.empty most)}"
  IO.println s!"too many files open (EMFILE): {say (recordRead me 24 ByteArray.empty most)}"
  IO.println s!"a path through a file (ENOTDIR): {say (recordRead me 20 ByteArray.empty most)}"
  IO.println s!"an empty file: {say (recordRead me 0 ByteArray.empty most)}"
  IO.println s!"cut short: {say (recordRead me 0 (saved.extract 0 60) most)}"
  IO.println s!"another identity's: {say (recordRead (Sha256.hash "node 0".toUTF8) 0 saved most)}"
  -- (read asking for one byte more than `most`: a longer file is not taken in part)
  let mut long := saved
  while long.size <= most do
    long := long ++ saved.extract 40 81
  IO.println s!"{long.size} bytes, over {most}: {say (recordRead me 0 long most)}"
  IO.println s!"the largest a record may be: {recordMost} bytes"
