import Sys
import Solana.VoteService

/-! The record of votes read from the disk as the vote service reads it when it starts (`Sys.readFileOrWhy`,
then `VoteService.recordRead`). A missing file is a fresh start. A file that is there and cannot be read
stops the service: a directory, which cannot be read even as root (EISDIR). And a file is read to its
end, however few bytes each read gives: here a pipe, whose first read gives only what was written so far. -/

def dir : String := "build/tests/vote-record-tmp"

def unlink (path : String) : IO Unit := do
  let c := path.toUTF8.push 0
  let _ ← Sys.syscall 87 (Unsafe.addr c + 24) 0 0 0 0 0

def rmdir (path : String) : IO Unit := do
  let c := path.toUTF8.push 0
  let _ ← Sys.syscall 84 (Unsafe.addr c + 24) 0 0 0 0 0

def me : ByteArray := Sha256.hash "node 3".toUTF8

def start (path : String) : IO String := do
  let (why, file) ← Sys.readFileOrWhy path (VoteService.recordMost + 1)
  let (wrong, votes) := VoteService.recordRead me why file VoteService.recordMost
  return if wrong == "" then s!"starts, with {votes.size} bytes of votes" else s!"REFUSES: {wrong}"

def main : IO Unit := do
  Sys.mkdir "build"
  Sys.mkdir "build/tests"
  Sys.mkdir dir
  let record := dir ++ "/vote-record.bin"
  let r : Voter.Block := ⟨99, Sha256.hash "R".toUTF8⟩
  let st := (Voter.start r 200 1000).block ⟨100, Sha256.hash "A".toUTF8⟩ r 1010
  let saved := VoteService.recordFile me st
  unlink record
  rmdir record
  IO.println s!"no record: {← start record}"
  let _ ← Sys.writeFileAtomic record saved
  IO.println s!"the record ({saved.size} bytes): {← start record}"
  unlink record
  Sys.mkdir record
  IO.println s!"a directory where the record goes: {← start record}"
  rmdir record
  let _ ← Sys.writeFileAtomic record ByteArray.empty
  IO.println s!"an empty file: {← start record}"
  unlink record
  let _ ← Sys.writeFileAtomic (dir ++ "/a-file") saved
  IO.println s!"a path through a file (ENOTDIR): {← start (dir ++ "/a-file/vote-record.bin")}"
  -- a pipe: the first part is in it before the read starts, the rest comes 200 ms later from another process
  let (rd, wr) ← Sys.pipe
  let _ ← Sys.write wr (saved.extract 0 40)
  let pid ← Sys.fork
  if pid == 0 then
    IO.sleep 200
    let _ ← Sys.write wr (saved.extract 40 saved.size)
    Sys.exit 0
  Sys.close wr
  let (why, got) ← Sys.readFileOrWhy s!"/proc/self/fd/{rd}" (VoteService.recordMost + 1)
  let _ ← Sys.waitChild
  Sys.close rd
  IO.println s!"read from a pipe in two parts: errno {why}, {got.size} bytes, the whole record: {got == saved}"
