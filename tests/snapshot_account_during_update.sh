#!/bin/sh
# `leansol account` while an incremental snapshot is applied to the store. The reader reads state.json, then
# opens the account's shard; an update that takes place between the two leaves it the new store's shard with
# the old store's slot. What it prints must be one store's: here, the account the incremental of slot 736
# created must not be shown in a store said to be of slot 520 (where it is not), whatever it does show.
#
# The reader is held between the two by a tracer (ptrace): stopped as it opens the shard's log, it waits
# there while the update runs to its end. (Where the client runs under qemu-user or Rosetta, which have no
# ptrace, the test says so and is skipped.)
#
#   tests/snapshot_account_during_update.sh      (needs build/leanc and build/leansol)
set -u
cd "$(dirname "$0")/.."
B=build/leansol
A=tests/snapshots/incremental
W=build/tests/account-during-update-$$
FULL=$A/snapshot-520-85ZeUv724kuiJ2fWVh3fJD7a6i9W558f31EMNLXsZTX4.tar.zst
I736=$A/incremental-snapshot-520-736-CbgZFJQGyeq8FpEcARXCN6Fh4aRi7s57jKdobkUUZt3B.tar.zst
CREATED=rknLaRMqG4QVtjnrC1Zj1X8xSTPNGdC3rSeeKCLgR1p
mkdir -p $W
pass=0
fail=0
ok() { echo "ok    $1"; pass=$((pass + 1)); }
bad() { echo "FAIL  $1"; fail=$((fail + 1)); }

# hold READER-ARGS... -- UPDATE-COMMAND: runs build/leansol with the reader's arguments under ptrace, and when it
# first opens a shard's log (accounts-NN.bin) runs the update (with /bin/sh -c) to its end, then lets it go on
cat > $W/hold.lean <<'EOF'
import Sys
import Solana.Wire

/-- A string's bytes with a zero after them, as the kernel takes it. -/
def cstr (s : String) : ByteArray := s.toUTF8.push 0

/-- An array of the addresses of `strs` (each held by the caller), ended by 0, as execve takes it. -/
def pointers (strs : Array ByteArray) : ByteArray := Id.run do
  let mut v := ByteArray.empty
  for s in strs do
    v := Wire.putU64 v (Unsafe.addr s + 24)
  return Wire.putU64 v 0

/-- Waits for child `pid` to stop or end: its status. -/
def waitFor (pid : UInt64) : IO UInt64 := do
  let st := Sys.scratch 8
  Mem.store64 (Unsafe.addr st + 24) 0
  let _ ← Sys.syscall 61 pid (Unsafe.addr st + 24) 0x40000000 0 0 0
  return (← Mem.load32 (Unsafe.addr st + 24)).toUInt64

/-- A word of the stopped tracee: PTRACE_PEEKUSER (3) of its registers, or PTRACE_PEEKDATA (2) of its memory. -/
def peek (request pid at_ : UInt64) : IO UInt64 := do
  let w := Sys.scratch 8
  let _ ← Sys.syscall 101 request pid at_ (Unsafe.addr w + 24) 0 0
  Mem.load64 (Unsafe.addr w + 24)

/-- The zero-ended string at `at_` in the tracee (up to 256 bytes). -/
def peekString (pid at_ : UInt64) : IO String := do
  let mut b := ByteArray.empty
  let mut done := false
  let mut k : UInt64 := 0
  while !done && k < 32 do
    let w ← peek 2 pid (at_ + 8 * k)
    for j in [0:8] do
      let c := (w >>> (8 * j.toUInt64)) &&& 0xFF
      if c == 0 then
        done := true
      if !done then
        b := b.push c.toUInt8
    k := k + 1
  return String.fromUTF8! b

/-- Whether `part` occurs in `s`. -/
def contains (s part : String) : Bool := Id.run do
  let b := s.toUTF8
  let p := part.toUTF8
  for i in [0:b.size + 1 - p.size] do
    if Wire.eqAt b i p 0 p.size then
      return true
  return false

def main : IO Unit := do
  let n ← Sys.argc
  let mut reader : Array ByteArray := (Array.empty : Array ByteArray).push (cstr "build/leansol")
  let mut update := ""
  let mut i := 1
  let mut after := false
  while i < n do
    let a ← Sys.arg i
    if a == "--" then
      after := true
    else if after then
      update := a
    else
      reader := reader.push (cstr a)
    i := i + 1
  let env := pointers Array.empty
  let pid ← Sys.fork
  if pid == 0 then
    -- PTRACE_TRACEME, then the reader
    if Sys.isErr (← Sys.syscall 101 0 0 0 0 0 0) then
      -- (no ptrace: an x86-64 program run by qemu-user or Rosetta on another machine)
      Sys.exit 77
    let argv := pointers reader
    let prog := reader[0]!
    let _ ← Sys.syscall 59 (Unsafe.addr prog + 24) (Unsafe.addr argv + 24) (Unsafe.addr env + 24) 0 0 0
    -- (the arguments are used after the call, so that they are there during it)
    IO.eprintln s!"hold: cannot run the reader ({prog.size} bytes of path, {reader.size} arguments, {argv.size + env.size} bytes of pointers)"
    Sys.exit 127
  -- stopped at its execve; from now on its system calls stop it, marked (PTRACE_SETOPTIONS, TRACESYSGOOD)
  let first ← waitFor pid
  if first &&& 0x7F == 0 && (first >>> 8) &&& 0xFF == 77 then
    IO.eprintln "hold: no ptrace here"
    Sys.exit 77
  let _ ← Sys.syscall 101 0x4200 pid 0 1 0 0
  let mut entering := true
  let mut held := false
  let mut ended := false
  while !held && !ended do
    let _ ← Sys.syscall 101 24 pid 0 0 0 0
    let status ← waitFor pid
    if status &&& 0x7F == 0 || status &&& 0xFF != 0x7F then
      ended := true
    else if (status >>> 8) &&& 0xFF == 0x85 then
      -- (orig_rax at 120 of the registers, rdi at 112: open, and the path it opens)
      if entering && (← peek 3 pid 120) == 2 then
        let path ← peekString pid (← peek 3 pid 112)
        if contains path "/accounts-" then
          held := true
          IO.eprintln s!"hold: the reader stopped opening {path}"
      entering := !entering
  if held then
    let sh := ((Array.empty : Array ByteArray).push (cstr "/bin/sh")).push (cstr "-c") |>.push (cstr update)
    let argv := pointers sh
    let up ← Sys.fork
    if up == 0 then
      let prog := sh[0]!
      let _ ← Sys.syscall 59 (Unsafe.addr prog + 24) (Unsafe.addr argv + 24) (Unsafe.addr env + 24) 0 0 0
      IO.eprintln s!"hold: cannot run the update ({prog.size} bytes of path, {sh.size} arguments, {argv.size + env.size} bytes of pointers)"
      Sys.exit 127
    let st ← waitFor up
    IO.eprintln s!"hold: the update ended with status {st}; the reader goes on"
    -- PTRACE_DETACH: the reader goes on, untraced
    let _ ← Sys.syscall 101 17 pid 0 0 0 0
    let _ ← waitFor pid
  else
    IO.eprintln "hold: the reader never opened a shard"
    Sys.exit 1
EOF
if ! build/leanc -I rt -I lib -o $W/hold $W/hold.lean 2> $W/hold.err; then
  echo "FAIL  the tracer could not be made"; cat $W/hold.err; exit 1
fi

for mode in "" --one-process; do
  s=$W/store$mode
  $B snapshot --file $FULL --accounts $s --workers 4 --nodes 127.0.0.1:9 > $W/load.txt 2>&1 ||
    { bad "full snapshot of slot 520"; tail -3 $W/load.txt; continue; }
  $W/hold account $CREATED --accounts $s -- \
    "$B snapshot $mode --incremental-file $I736 --accounts $s --nodes 127.0.0.1:9 > $W/update.txt 2>&1" > $W/out.txt 2> $W/hold.txt
  if [ $? -eq 77 ]; then
    echo "skip  no ptrace here (an x86-64 program run by qemu-user or Rosetta): the reader cannot be held"; continue
  fi
  grep -q "^result       applied, verified" $W/update.txt && grep -q "the reader stopped opening" $W/hold.txt &&
    ok "the incremental of slot 736 applied while the reader is held${mode:+ ($mode)}" ||
    { bad "the incremental of slot 736 not applied while the reader is held${mode:+ ($mode)}"; cat $W/hold.txt; tail -2 $W/update.txt; }
  if grep -q "^lamports     5000000000 " $W/out.txt && grep -q "store of slot 520)" $W/out.txt; then
    bad "  the account slot 736 created is shown in a store said to be of slot 520:"; grep -E "^lamports|^last" $W/out.txt
  elif grep -q "^lamports     5000000000 " $W/out.txt && grep -q "store of slot 736)" $W/out.txt; then
    ok "  the reader shows the account in the store of slot 736"
  elif grep -q "no such account at slot 520" $W/out.txt; then
    ok "  the reader shows the store of slot 520, without the account"
  else
    bad "  the reader shows neither store:"; cat $W/out.txt
  fi
done

echo "snapshot_account_during_update: $pass passed, $fail failed"
[ $fail -eq 0 ]
