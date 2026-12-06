import Sys

/-! The node's identity file. A new key is made only where there is no file: `Sys.readFileOrWhy` tells
a missing file apart from one that is there and cannot be read, and `Sys.createFileNew` puts a file in
place without ever replacing one, nor writing through a link left where its temporary file goes. -/

def dir : String := "build/tests/identity-tmp"

def unlink (path : String) : IO Unit := do
  let c := path.toUTF8.push 0
  let _ ← Sys.syscall 87 (Unsafe.addr c + 24) 0 0 0 0 0

def chmod (path : String) (mode : UInt64) : IO Unit := do
  let c := path.toUTF8.push 0
  let _ ← Sys.syscall 90 (Unsafe.addr c + 24) mode 0 0 0 0

def symlink (target path : String) : IO Unit := do
  let t := target.toUTF8.push 0
  let c := path.toUTF8.push 0
  let _ ← Sys.syscall 88 (Unsafe.addr t + 24) (Unsafe.addr c + 24) 0 0 0 0

def bytes (v : UInt8) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity 32
  for _ in [0:32] do
    b := b.push v
  return b

def main : IO Unit := do
  Sys.mkdir "build"
  Sys.mkdir "build/tests"
  Sys.mkdir dir
  let key := dir ++ "/identity.key"
  let other := dir ++ "/other"
  let pid ← Sys.getpid
  let keyTmp := s!"{key}.{pid}.tmp"
  let otherTmp := s!"{other}.{pid}.tmp"
  unlink key
  unlink keyTmp
  unlink other
  unlink otherTmp
  let (why, _) ← Sys.readFileOrWhy key 64
  IO.println s!"no file: errno {why}"
  IO.println s!"a key made: {← Sys.createFileNew key (bytes 1) 0x180}"
  let (why, saved) ← Sys.readFileOrWhy key 64
  IO.println s!"read back: errno {why}, {saved.size} bytes, as written: {saved == bytes 1}"
  IO.println s!"another made over it: {← Sys.createFileNew key (bytes 2) 0x180}"
  let (_, still) ← Sys.readFileOrWhy key 64
  IO.println s!"the first kept: {still == bytes 1}; no temporary file left: {(← Sys.readFileOrWhy keyTmp 64).1 == 2}"
  -- a file that is there and cannot be read is not taken for a missing one (as root it can be read)
  chmod key 0
  let (why, _) ← Sys.readFileOrWhy key 64
  IO.println s!"unreadable: told apart from missing: {why != 2}"
  chmod key 0x180
  -- a link left where the temporary file goes (to a file that is not there): not written through
  symlink "other.target" otherTmp
  IO.println s!"with a link where the temporary file goes: made {← Sys.createFileNew other (bytes 3) 0x180}, the link's target written: {(← Sys.readFileOrWhy (dir ++ "/other.target") 64).1 != 2}"
  let (_, made) ← Sys.readFileOrWhy other 64
  IO.println s!"and the file is the new key: {made == bytes 3}"
  -- Another creator has staged its bytes but has not published them yet.
  let marker := dir ++ "/marker"
  let pending := marker ++ ".tmp"
  unlink marker
  unlink pending
  let _ ← Sys.writeFileAtomic pending "first".toUTF8
  let made ← Sys.createFileNew marker "second".toUTF8 0x180
  IO.println s!"new marker published intact: {made && (← Sys.readFile marker 64) == "second".toUTF8}"
  IO.println s!"the other pending marker is intact: {(← Sys.readFile pending 64) == "first".toUTF8}"
  unlink marker
  unlink pending
