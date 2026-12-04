import Sys

/-! How `leansol replay --live` takes a stop (`Sys.holdStopSignals`, `Sys.stopAsked`): SIGTERM and SIGINT
held back no longer end the process, and wait until it looks for them, between blocks; a second one sent
while the state is being saved waits too, and changes nothing; a process forked afterwards holds them back
as well, so that a stop sent to the whole process group is the executor's to act on. -/

def say (what : String) (got : UInt64) : IO Unit :=
  IO.println s!"{what}: {if got == 0 then "none" else if got == 15 then "SIGTERM" else if got == 2 then "SIGINT" else s!"signal {got}"}"

/-- Waits for the child `pid` and gives its exit status as the kernel reports it. -/
def waitFor (pid : UInt64) : IO UInt64 := do
  let st := Sys.scratch 8
  let p := Unsafe.addr st
  Mem.store64 (p + 24) 0
  let _ ← Sys.syscall 61 pid (p + 24) 0 0 0 0
  return (← Mem.load64 (p + 24)) &&& 0xFFFF

def main : IO Unit := do
  Sys.holdStopSignals
  let me ← Sys.getpid
  say "nothing sent" (← Sys.stopAsked)
  Sys.kill me 15
  IO.println "SIGTERM sent to itself: still running"
  say "asked" (← Sys.stopAsked)
  say "asked again" (← Sys.stopAsked)
  Sys.kill me 2
  say "SIGINT sent, asked" (← Sys.stopAsked)
  -- (a second stop, as during the save: it waits, pending, and is the same one)
  Sys.kill me 15
  Sys.kill me 15
  say "two SIGTERMs sent, asked" (← Sys.stopAsked)
  say "asked again" (← Sys.stopAsked)
  -- a process forked after the hold holds them back too: it takes its SIGTERM and says so by its exit code
  let pid ← Sys.fork
  if pid == 0 then
    Sys.kill (← Sys.getpid) 15
    Sys.exit (← Sys.stopAsked)
  let status ← waitFor pid
  IO.println s!"a child sent SIGTERM: {if (status &&& 0x7F) != 0 then s!"KILLED by signal {status &&& 0x7F}" else s!"exited by itself, with code {status >>> 8} (it took SIGTERM: {status >>> 8 == 15})"}"
