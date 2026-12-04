import Sys
import Solana.Leader

/-! The record of the last slot led, read from the disk as the executor reads it when it starts with
`--identity` (`Sys.readFileOrWhy`, then `Leader.ledOf`). A missing file is a node that never led. A file
that is there and cannot be read stops it: a directory, which cannot be read even as root (EISDIR). -/

def dir : String := "build/tests/led-tmp"

def rmdir (path : String) : IO Unit := do
  let c := path.toUTF8.push 0
  let _ ← Sys.syscall 84 (Unsafe.addr c + 24) 0 0 0 0 0

def start (path : String) : IO String := do
  let (why, file) ← Sys.readFileOrWhy path 9
  let (wrong, slot) := Leader.ledOf why file
  return if wrong == "" then s!"leads after slot {slot}" else s!"REFUSES: {wrong}"

def main : IO Unit := do
  Sys.mkdir "build"
  Sys.mkdir "build/tests"
  Sys.mkdir dir
  let led := dir ++ "/led.bin"
  Sys.unlink led
  rmdir led
  IO.println s!"no record: {← start led}"
  let _ ← Sys.writeFileDurable led dir (Wire.putU64 ByteArray.empty 475632540)
  IO.println s!"the record, as the executor writes it: {← start led}"
  Sys.unlink led
  Sys.mkdir led
  IO.println s!"a directory where the record goes: {← start led}"
  rmdir led
  let _ ← Sys.writeFileAtomic led ByteArray.empty
  IO.println s!"an empty file: {← start led}"
  let _ ← Sys.writeFileAtomic led (Wire.putU64 ByteArray.empty 475632540 |>.push 7)
  IO.println s!"9 bytes: {← start led}"
  Sys.unlink led
  let _ ← Sys.writeFileAtomic (dir ++ "/a-file") (Wire.putU64 ByteArray.empty 1)
  IO.println s!"a path through a file (ENOTDIR): {← start (dir ++ "/a-file/led.bin")}"
