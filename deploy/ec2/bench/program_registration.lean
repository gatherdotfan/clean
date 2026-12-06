import Parallel
import Crypto.Sha256
import Sys

/-! What registering a transaction's programs costs the executor on every transaction it sends a worker
(`RunReplay.step`): `Bank.withPrograms keys false` on the transaction's accounts, then `Parallel.Worker.lacks`
for the worker it goes to. In ns per transaction, for 4, 8, 12, 16, 32 and 64 accounts, of which 1 to 3 are
upgradeable programs and one is a program of the second loader:

- `steady`: every program registered already, and held by the worker (what nearly every transaction is);
- `register`: none registered, their code among the accounts (as `RunReplay.gather` adds it), so each is
  read and verified; the worker holds none.

What is registered (each address, from when it is callable, the size of its code, whether it failed and
how much code it has) and what `lacks` gives are hashed into `digest`, which must be the same before and
after a change.

    build/leanc -I rt -I lib -I client -o build/bench-programs deploy/ec2/bench/program_registration.lean
    taskset -c 3 build/bench-programs [rounds] [1: steady only, 2: register only] [only this many accounts] -/

/-- `n` bytes made from `seed`. -/
def bytesOf (seed : UInt64) (n : Nat) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity (n + 8)
  let mut x := seed ||| 1
  while b.size < n do
    x := x ^^^ (x <<< 13)
    x := x ^^^ (x >>> 7)
    x := x ^^^ (x <<< 17)
    b := Wire.putU64 b x
  return b.extract 0 n

def tokenOwner : ByteArray := bytesOf 5 32

/-- `count` accounts as a transaction's: `programs` upgradeable programs (code from `codes`), one program of the
second loader (`token`), the rest token accounts and wallets. With `code`, also the program data accounts
after them. Returns the accounts and the addresses of the first `count`. -/
def accountsOf (count programs : Nat) (codes : Array ByteArray) (token : ByteArray) (code : Bool) (seed : UInt64) :
    Array Sbpf.Account × Array ByteArray := Id.run do
  let mut accounts : Array Sbpf.Account := Array.emptyWithCapacity (count + programs)
  let mut holders : Array Sbpf.Account := Array.emptyWithCapacity programs
  for i in [0:count] do
    let key := bytesOf (seed * 1000 + i.toUInt64 + 1) 32
    if i >= 2 && i < 2 + programs then
      let holder := bytesOf (seed * 1000 + i.toUInt64 + 500) 32
      accounts := accounts.push ⟨key, Sbpf.loaderId, 1141440, Fast.push32 ByteArray.empty 2 ++ holder, true⟩
      let elf := if h : (i - 2) % codes.size < codes.size then codes[(i - 2) % codes.size] else ByteArray.empty
      let data := (Wire.putU64 (Fast.push32 ByteArray.empty 3) (300000000 + i.toUInt64)).push 1 ++ bytesOf 9 32 ++ elf
      holders := holders.push ⟨holder, Sbpf.loaderId, 5000000000, data, false⟩
    else if i == count - 1 then
      accounts := accounts.push ⟨key, Bank.loaderV2, 1141440, token, true⟩
    else if i % 3 == 0 then
      accounts := accounts.push ⟨key, Sbpf.systemProgram, 1000000000 + i.toUInt64, ByteArray.empty, false⟩
    else
      accounts := accounts.push ⟨key, tokenOwner, 2039280, bytesOf (seed + i.toUInt64) 165, false⟩
  let mut keys : Array ByteArray := Array.emptyWithCapacity count
  for a in accounts do
    keys := keys.push a.key
  let mut all := accounts
  if code then
    for a in holders do
      all := all.push a
  return (all, keys)

/-- What `m` has registered, as bytes. -/
def registered (m : Sbpf.Machine) : ByteArray := Id.run do
  let mut b := ByteArray.empty
  for hi : i in [0:m.ids.size] do
    b := b ++ m.ids[i]
    if h : i < m.programs.size then
      let p := m.programs[i]
      b := Wire.putU64 (Wire.putU64 (Wire.putU64 (Wire.putU64 b p.since) p.holderSize.toUInt64) p.count.toUInt64)
        (if p.packed then 1 else 0) ++ p.error.toUTF8
  return b

def lacked (r : Array ByteArray × Array ByteArray) : ByteArray := Id.run do
  let mut b := ByteArray.empty
  for x in r.1 do
    b := b ++ x
  for x in r.2 do
    b := b ++ x
  return b

/-- `xs` in order. -/
def sorted (xs : Array UInt64) : Array UInt64 := Id.run do
  let mut out : Array UInt64 := Array.emptyWithCapacity xs.size
  for x in xs do
    let mut next : Array UInt64 := Array.emptyWithCapacity (out.size + 1)
    let mut put := false
    for y in out do
      if !put && x < y then
        next := next.push x
        put := true
      next := next.push y
    out := if put then next else next.push x
  return out

def median (xs : Array UInt64) : UInt64 :=
  let s := sorted xs
  if h : s.size / 2 < s.size then s[s.size / 2] else 0

/-- Command-line argument `i` as a number, or `default`. -/
def argNat (i : Nat) (default : Nat) : IO Nat := do
  if (← Sys.argc) <= i then
    return default
  let s := (← Sys.arg i).toUTF8
  let mut n := 0
  for c in s do
    if c >= 48 && c <= 57 then
      n := 10 * n + (c - 48).toNat
  return if n == 0 then default else n

def main : IO Unit := do
  let rounds ← argNat 1 15
  -- (1: only the steady case is timed, 2: only registering; for counting instructions)
  let only ← argNat 2 0
  -- (and only this many accounts)
  let onlyCount ← argNat 3 0
  let codes := #[← IO.FS.readBinFile "tests/programs/noop.so", ← IO.FS.readBinFile "tests/programs/counter.so",
    ← IO.FS.readBinFile "tests/programs/vault.so"]
  let token ← IO.FS.readBinFile "tests/programs/pinocchio_token_program.so"
  let empty := Sbpf.Machine.create ⟨300000100, 0, 700, 701, 0⟩ 200000
  let ring ← Ipc.Ring.createLazy 2 4096 (← Ipc.Waiter.create)
  let fresh : Parallel.Worker := ⟨ring, ring, Array.emptyWithCapacity 0, Array.replicate 64 0,
    Array.emptyWithCapacity 64, Array.emptyWithCapacity 0, false, 0, Array.emptyWithCapacity 0⟩
  let mut digest := Sha256.hash ByteArray.empty
  let mut out := ""
  for count in #[4, 8, 12, 16, 32, 64] do
    let programs := if count <= 8 then 1 else if count <= 16 then 2 else 3
    -- (two copies of each input, used in turn, so that nothing is computed once for every call)
    let (withCode, keys) := accountsOf count programs codes token true count.toUInt64
    let (steadyAccounts, _) := accountsOf count programs codes token false count.toUInt64
    let (steadyCopy, keysCopy) := accountsOf count programs codes token false count.toUInt64
    -- every program registered, and the worker holding each
    let ready := ((⟨empty, withCode, ByteArray.empty, 5000⟩ : Bank.Bank).withPrograms keys false).machine
    let (lacking, _) := fresh.lacks ready steadyAccounts
    let mut versions : Array ByteArray := Array.emptyWithCapacity lacking.size
    for key in lacking do
      versions := versions.push (Parallel.versionOf ready key)
    let worker := fresh.withPrograms versions
    digest := Sha256.hash (digest ++ registered ready ++ lacked (fresh.lacks ready steadyAccounts)
      ++ registered ((⟨ready, steadyAccounts, ByteArray.empty, 5000⟩ : Bank.Bank).withPrograms keys false).machine
      ++ registered ((⟨ready, withCode, ByteArray.empty, 5000⟩ : Bank.Bank).withPrograms keys true).machine
      ++ lacked (worker.lacks ready steadyAccounts))
    let calls := if onlyCount == 0 || onlyCount == count then 20000 else 0
    let mut tw : Array UInt64 := Array.emptyWithCapacity rounds
    let mut tl : Array UInt64 := Array.emptyWithCapacity rounds
    let mut tr : Array UInt64 := Array.emptyWithCapacity rounds
    let mut sum := 0
    for _ in [0:rounds] do
      let t0 ← Sys.nowUs
      for i in [0:(if only == 2 then 0 else calls)] do
        let (acc, ks) := if i % 2 == 0 then (steadyAccounts, keys) else (steadyCopy, keysCopy)
        sum := sum + ((⟨ready, acc, ByteArray.empty, 5000⟩ : Bank.Bank).withPrograms ks false).machine.ids.size
      let t1 ← Sys.nowUs
      for i in [0:(if only == 2 then 0 else calls)] do
        let acc := if i % 2 == 0 then steadyAccounts else steadyCopy
        sum := sum + (worker.lacks ready acc).1.size
      let t2 ← Sys.nowUs
      for i in [0:(if only == 1 || calls == 0 then 0 else 20)] do
        let ks := if i % 2 == 0 then keys else keysCopy
        let m := ((⟨empty, withCode, ByteArray.empty, 5000⟩ : Bank.Bank).withPrograms ks false).machine
        sum := sum + m.ids.size + (fresh.lacks m withCode).1.size
      let t3 ← Sys.nowUs
      tw := tw.push (1000 * (t1 - t0) / (max calls 1).toUInt64)
      tl := tl.push (1000 * (t2 - t1) / (max calls 1).toUInt64)
      tr := tr.push (1000 * (t3 - t2) / 20)
    out := out ++ s!"{count} keys ({programs} upgradeable): steady withPrograms {median tw} ns, lacks {median tl} ns; register {median tr} ns ({sum})\n"
  IO.print out
  IO.println s!"digest {Base58.encode digest}"
