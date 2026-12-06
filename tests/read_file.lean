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

/-- `readAllFrom` of the file at `path` (which holds `data`), starting with room for `room` bytes. -/
def grown (path : String) (data : ByteArray) (room max : Nat) : IO String := do
  let fd ← Sys.openFile path 0
  let (why, g) ← Sys.readAllFrom fd room max
  Sys.close fd
  return s!"errno {why}, {g.size} bytes, the file's first: {g == data.extract 0 g.size}"

/-- `readFrom` of the file at `path` (which holds `data`), starting with room for `room` bytes. -/
def rest (path : String) (data : ByteArray) (room max : Nat) : IO String := do
  let fd ← Sys.openFile path 0
  let f ← Sys.readFrom fd room max
  Sys.close fd
  return s!"{f.size} bytes, the file's first: {f == data.extract 0 f.size}"

/-- The first part is available immediately, with the rest of the same program arriving later. -/
def streamedProgram : IO Unit := do
  let program ← IO.FS.readBinFile "tests/programs/noop.so"
  let first := program.extract 0 32
  let (rd, wr) ← Sys.pipe
  let _ ← Sys.writeFully wr first
  let pid ← Sys.fork
  if pid == 0 then
    IO.sleep 200
    let _ ← Sys.writeFully wr (program.extract 32 program.size)
    Sys.exit 0
  Sys.close wr
  let got ← Sys.readFile s!"/proc/self/fd/{rd}" (program.size + 1)
  let _ ← Sys.waitChild
  Sys.close rd
  IO.println s!"two writes: {got.size} bytes, whole program: {got == program}"
  -- Preserve the distinct error contracts when a nonblocking pipe has only its prefix available.
  let (rd, wr) ← Sys.pipe
  Sys.setNonBlocking rd
  let _ ← Sys.writeFully wr first
  let prefix ← Sys.readFrom rd first.size program.size
  let _ ← Sys.writeFully wr first
  let (why, discarded) ← Sys.readAllFrom rd first.size program.size
  Sys.close wr
  Sys.close rd
  IO.println s!"after EAGAIN: readFrom kept the prefix: {prefix == first}, readAllFrom errno {why}, {discarded.size} bytes"

/-- The runtime reports fatal file errors to stderr and exits, so observe it from the parent. -/
def runtimeReadError (path : String) : IO Unit := do
  let (rd, wr) ← Sys.pipe
  let pid ← Sys.fork
  if pid == 0 then
    Sys.close rd
    let _ ← Sys.syscall 33 wr 2 0 0 0 0
    Sys.close wr
    let _ ← IO.FS.readBinFile path
    Sys.exit 0
  Sys.close wr
  let (_, status) ← Sys.waitChild
  let message ← Sys.read rd 512
  Sys.close rd
  let expected := s!"cannot read file: {path}\n"
  IO.println s!"runtime read of directory: exit {status / 256}, path diagnosed: {message == expected.toUTF8}"

def main : IO Unit := do
  Sys.mkdir "build"
  Sys.mkdir "build/tests"
  Sys.mkdir dir
  streamedProgram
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
  -- (a file that holds more than the room it was said to need: the room grows, twice over each time,
  -- up to the most allowed)
  IO.println s!"readAllFrom, room 7, 128 MiB allowed: {← grown path data 7 0x8000000}"
  IO.println s!"readAllFrom, room 7, 50000 allowed: {← grown path data 7 50000}"
  IO.println s!"readAllFrom, room 7, 100000 allowed: {← grown path data 7 100000}"
  IO.println s!"readAllFrom, room 99999, 100001 allowed: {← grown path data 99999 100001}"
  IO.println s!"readFrom, room 7, 128 MiB allowed: {← rest path data 7 0x8000000}"
  IO.println s!"readFrom, room 7, 50000 allowed: {← rest path data 7 50000}"
  IO.println s!"readFrom, room 100000, 100001 allowed: {← rest path data 100000 100001}"
  let _ ← Sys.writeFileAtomic path ByteArray.empty
  let f ← Sys.readFile path 64
  let (why, g) ← Sys.readFileOrWhy path 64
  IO.println s!"an empty file: readFile {f.size} bytes; readFileOrWhy errno {why}, {g.size} bytes"
  let empty ← IO.FS.readBinFile path
  IO.println s!"runtime read of empty file: {empty.size} bytes"
  runtimeReadError dir
  Sys.unlink path
  let (why, g) ← Sys.readFileOrWhy path 64
  IO.println s!"no file: readFile {(← Sys.readFile path 64).size} bytes; readFileOrWhy errno {why}, {g.size} bytes"
  -- (/proc says its files hold 0 bytes; what is read is what is there)
  let s ← Sys.readFile "/proc/self/status" 65536
  let (why, t) ← Sys.readFileOrWhy "/proc/self/status" 65536
  IO.println s!"/proc/self/status: readFile starts \"Name:\": {s.extract 0 5 == "Name:".toUTF8}; readFileOrWhy errno {why}, starts \"Name:\": {t.extract 0 5 == "Name:".toUTF8}"
