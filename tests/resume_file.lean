import Sys
import Solana.Accounts
import Solana.Resume

/-! The state `leansol replay --live` saved, read from the disk as replay reads it when it starts
(`Sys.readFileOrWhy`, `Sys.sizeOrWhy`, then `Resume`), and the new log it makes only where there is none or an
empty one (`Accounts.Shard.createEmpty`). A missing bank.bin is a first start; one that is there and cannot be
read, or is damaged, stops it, and the log of changes is left as it was. -/

def dir : String := "build/tests/resume-tmp"

def rmdir (path : String) : IO Unit := do
  let c := path.toUTF8.push 0
  let _ ← Sys.syscall 84 (Unsafe.addr c + 24) 0 0 0 0 0

def bytes (n : Nat) (fill : UInt8) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity n
  for _ in [0:n] do
    b := b.push fill
  return b

def logPath : String := Accounts.Shard.path dir "accounts" 0

def logSize : IO String := do
  let (why, size) ← Sys.sizeOrWhy logPath
  return if why == 0 then s!"{size} bytes" else s!"errno {why}"

/-- What a start with `--live` does here, as replay decides it; and, starting from the snapshot, the new log. -/
def start (bank : String) : IO String := do
  let (why, saved) ← Sys.readFileOrWhy bank (Resume.bankMost + 1)
  let (logWhy, size) ← Sys.sizeOrWhy logPath
  let (wrong, resumed) := Resume.bankStart true false why saved logWhy size
  if wrong != "" then
    return s!"STOPS: {wrong} (the log: {← logSize})"
  if resumed then
    return s!"goes on from slot {Wire.u64 saved 8} (the log: {← logSize})"
  let shard ← Accounts.Shard.createEmpty dir 0 7
  return s!"starts from the snapshot, {if shard.failed then "but the new log FAILED" else "with a new log"} (the log: {← logSize})"

def main : IO Unit := do
  Sys.mkdir "build"
  Sys.mkdir "build/tests"
  Sys.mkdir dir
  let bank := dir ++ "/bank.bin"
  Sys.unlink bank
  rmdir bank
  Sys.unlink logPath
  IO.println s!"nothing saved, no log: {← start bank}"
  IO.println s!"nothing saved, the empty log a start left: {← start bank}"
  let _ ← Sys.writeFileAtomic logPath (bytes 13181 4)
  IO.println s!"no bank.bin beside a log with bytes: {← start bank}"
  let lone ← Accounts.Shard.createEmpty dir 0 7
  IO.println s!"a new log over it anyway: {if lone.failed then "refused" else "MADE"} (the log: {← logSize})"
  let saved := Resume.bankMagic ++ Wire.putU64 ByteArray.empty 1180 ++ bytes (2168 - 16) 7 ++ bytes (32 * 151) 9
  let _ ← Sys.writeFileAtomic bank saved
  IO.println s!"bank.bin as a checkpoint writes it: {← start bank}"
  let _ ← Sys.writeFileAtomic bank (saved.extract 0 2000)
  IO.println s!"bank.bin cut short: {← start bank}"
  let _ ← Sys.writeFileAtomic bank ByteArray.empty
  IO.println s!"bank.bin empty: {← start bank}"
  Sys.unlink bank
  Sys.mkdir bank
  IO.println s!"a directory where bank.bin goes: {← start bank}"
  rmdir bank
  let _ ← Sys.writeFileAtomic (dir ++ "/a-file") (bytes 8 1)
  IO.println s!"a path through a file (ENOTDIR): {← start (dir ++ "/a-file/bank.bin")}"
  -- the files an epoch's turn and a checkpoint leave beside bank.bin
  let keys := dir ++ "/stake-keys.bin"
  Sys.unlink keys
  let (kWhy, kFile) ← Sys.readFileOrWhy keys 129
  IO.println s!"stake-keys.bin missing: {(Resume.stakeKeysOf kWhy kFile 128).1}"
  let _ ← Sys.writeFileAtomic keys (bytes 64 2)
  let (kWhy, kFile) ← Sys.readFileOrWhy keys 129
  IO.println s!"stake-keys.bin as saved: {(Resume.stakeKeysOf kWhy kFile 128).2.size / 32} addresses"
  let stakes := dir ++ "/stakes-12.bin"
  Sys.unlink stakes
  rmdir stakes
  let (sWhy, sFile) ← Sys.readFileOrWhy stakes 1001
  let (sWrong, there) := Resume.stakesOf 12 sWhy sFile 1000
  IO.println s!"stakes-12.bin missing: {if sWrong != "" then s!"STOPS: {sWrong}" else if there then "taken" else "none further"}"
  Sys.mkdir stakes
  let (sWhy, sFile) ← Sys.readFileOrWhy stakes 1001
  IO.println s!"a directory where stakes-12.bin goes: STOPS: {(Resume.stakesOf 12 sWhy sFile 1000).1}"
  rmdir stakes
  let rewards := dir ++ "/rewards.bin"
  Sys.unlink rewards
  let (rWhy, rFile) ← Sys.readFileOrWhy rewards 4097
  IO.println s!"rewards.bin missing while rewards are paid: STOPS: {Resume.rewardsOf rWhy rFile 4096 ByteArray.empty}"
