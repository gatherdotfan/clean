import Sys

/-! Reading a whole file (`Sys.readFile`, `Sys.readFileOrWhy`) takes room for what the file holds, not for
the most it may hold: a block file is read with up to 128 MiB allowed, and a buffer that size for every
read was a mapping of 128 MiB made and given back a few times a block. The bytes read are the file's, up
to the most asked for; a file that does not say its size (in /proc) is read with all the room allowed. -/

def dir : String := "build/tests/read-tmp"

/-- How many bytes the array has room for (its capacity word). -/
def room (b : ByteArray) : IO UInt64 := Mem.load64 (Unsafe.addr b + 16)

def bytes (n : Nat) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity n
  for k in [0:n] do
    b := b.push (k % 251).toUInt8
  return b

def main : IO Unit := do
  Sys.mkdir "build"
  Sys.mkdir "build/tests"
  Sys.mkdir dir
  let path := dir ++ "/a-block"
  let data := bytes 100000
  let _ ← Sys.writeFileAtomic path data
  let f ← Sys.readFile path 0x8000000
  IO.println s!"readFile, 128 MiB allowed: {f.size} bytes, the file's: {f == data}, room for at most 100001: {(← room f) <= 100001}"
  let (why, g) ← Sys.readFileOrWhy path (0x8000000 + 1)
  IO.println s!"readFileOrWhy, 128 MiB allowed: errno {why}, {g.size} bytes, the file's: {g == data}, room for at most 100001: {(← room g) <= 100001}"
  let f ← Sys.readFile path 1000
  IO.println s!"readFile, 1000 allowed: {f.size} bytes, the file's first: {f == data.extract 0 1000}"
  let (why, g) ← Sys.readFileOrWhy path 100000
  IO.println s!"readFileOrWhy, exactly its size allowed: errno {why}, {g.size} bytes, the file's: {g == data}"
  let (why, g) ← Sys.readFileOrWhy path 100001
  IO.println s!"readFileOrWhy, a byte more than its size allowed: errno {why}, {g.size} bytes"
  let _ ← Sys.writeFileAtomic path ByteArray.empty
  let f ← Sys.readFile path 64
  let (why, g) ← Sys.readFileOrWhy path 64
  IO.println s!"an empty file: readFile {f.size} bytes; readFileOrWhy errno {why}, {g.size} bytes"
  Sys.unlink path
  let (why, g) ← Sys.readFileOrWhy path 64
  IO.println s!"no file: readFile {(← Sys.readFile path 64).size} bytes; readFileOrWhy errno {why}, {g.size} bytes"
  -- (/proc says its files hold 0 bytes; what is read is what is there)
  let s ← Sys.readFile "/proc/self/status" 65536
  let (why, t) ← Sys.readFileOrWhy "/proc/self/status" 65536
  IO.println s!"/proc/self/status: readFile starts \"Name:\": {s.extract 0 5 == "Name:".toUTF8}; readFileOrWhy errno {why}, starts \"Name:\": {t.extract 0 5 == "Name:".toUTF8}"
