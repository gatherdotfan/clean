import Double
import Crypto.Sha256
import Crypto.Ed25519
import Crypto.Keccak
import Crypto.Secp256k1
import Crypto.Poseidon
import Crypto.Bn254
import Crypto.Blake3
import Encoding.Base58
import Encoding.Base64
import Solana.Wire
import Solana.Jit

/-!
# The parts of the virtual machine that do not execute anything

Loading programs (ELF files, sBPF versions 0 to 3), the address space, the
arithmetic of the instruction set, accounts and the rules about changing
them, program-derived addresses, and the layouts programs and the runtime
exchange. `Solana.Native` builds the programs that are part of the runtime
on this, and `Solana.Sbpf` the interpreter.
-/

namespace Sbpf

-- (The virtual address space of a program, `programStart` to `stackBytes`, is laid out in `Solana.Jit`.)
def heapBytes : Nat := 32768
/-- How deep programs may call one another (the top-level instruction is 1). -/
def maxInstructionDepth : Nat := 5
/-- How much an account's data may grow within one instruction. -/
def maxGrowth : Nat := 10240

-- How processing an instruction ended.
def finished : UInt64 := 0
def accessViolation : UInt64 := 1
def divideByZero : UInt64 := 2
def unsupportedInstruction : UInt64 := 3
def callDepthExceeded : UInt64 := 4
def budgetExceeded : UInt64 := 5
def unsupportedSyscall : UInt64 := 6
def executionOverrun : UInt64 := 7
def aborted : UInt64 := 8
def programFailed : UInt64 := 9
def privilegeEscalation : UInt64 := 10
def unknownProgram : UInt64 := 11
def accountRule : UInt64 := 12
def unbalanced : UInt64 := 13
def missingAccount : UInt64 := 14
def invalidRealloc : UInt64 := 15
def invalidSeeds : UInt64 := 16
def meterExceeded : UInt64 := 17
def runtimeError : UInt64 := 18

def statusName (s : UInt64) : String :=
  if s == 0 then "finished"
  else if s == 1 then "access violation"
  else if s == 2 then "divide by zero"
  else if s == 3 then "unsupported instruction"
  else if s == 4 then "call depth exceeded"
  else if s == 5 then "compute budget exceeded"
  else if s == 6 then "unsupported system call"
  else if s == 7 then "execution ran past the end of the program"
  else if s == 8 then "program aborted"
  else if s == 9 then "program returned an error"
  else if s == 10 then "a call asked for a signature or write access the caller does not have"
  else if s == 11 then "call to a program that is not loaded"
  else if s == 12 then "account rule violated"
  else if s == 13 then "lamports were created or destroyed"
  else if s == 14 then "an account the call refers to was not passed in"
  else if s == 15 then "an account grew by more than 10240 bytes"
  else if s == 17 then "compute budget exceeded"
  else if s == 18 then "refused by the runtime"
  else "the seeds do not derive a valid program address"

-- System calls, numbered here; programs name them and the loader resolves the names.
def sysLog : UInt64 := 1
def sysLog64 : UInt64 := 2
def sysLogPubkey : UInt64 := 3
def sysMemcpy : UInt64 := 4
def sysMemmove : UInt64 := 5
def sysMemset : UInt64 := 6
def sysMemcmp : UInt64 := 7
def sysSha256 : UInt64 := 8
def sysClock : UInt64 := 9
def sysAbort : UInt64 := 10
def sysLogUnits : UInt64 := 11
def sysInvoke : UInt64 := 12
def sysRent : UInt64 := 13
def sysSetReturn : UInt64 := 14
def sysGetReturn : UInt64 := 15
def sysStackHeight : UInt64 := 16
def sysGetSysvar : UInt64 := 17
def sysFindAddress : UInt64 := 18
def sysCreateAddress : UInt64 := 19
def sysSibling : UInt64 := 20
def sysPanic : UInt64 := 21
def sysInvokeRust : UInt64 := 22
def sysLogData : UInt64 := 23
def sysRemaining : UInt64 := 24
def sysEpochSchedule : UInt64 := 25
def sysEpochRewards : UInt64 := 26
def sysLastRestart : UInt64 := 27
def sysEpochStake : UInt64 := 28
def sysKeccak : UInt64 := 29
def sysBlake3 : UInt64 := 30
def sysSecpRecover : UInt64 := 31
def sysCurveValidate : UInt64 := 32
def sysCurveOp : UInt64 := 33
def sysCurveMsm : UInt64 := 34
def sysPoseidon : UInt64 := 35
def sysAllocFree : UInt64 := 36
def sysBn128 : UInt64 := 37
def sysBn128Convert : UInt64 := 38
def sysCurveDecompress : UInt64 := 39
def sysCurvePairing : UInt64 := 40
def sysSha512 : UInt64 := 41
def sysBigModExp : UInt64 := 42
def sysUnknown : UInt64 := 255

/-- True when the NUL-terminated string at `b[o ..]` equals `name`. -/
def cstrIs (b : ByteArray) (o : Nat) (name : String) : Bool :=
  let n := name.toUTF8
  o <= b.size && Wire.eqAt b o n 0 n.size && Wire.u8 b (o + n.size) == 0

def syscallId (b : ByteArray) (o : Nat) : UInt64 :=
  if cstrIs b o "sol_log_" then sysLog
  else if cstrIs b o "sol_log_64_" then sysLog64
  else if cstrIs b o "sol_log_pubkey" then sysLogPubkey
  else if cstrIs b o "sol_memcpy_" then sysMemcpy
  else if cstrIs b o "sol_memmove_" then sysMemmove
  else if cstrIs b o "sol_memset_" then sysMemset
  else if cstrIs b o "sol_memcmp_" then sysMemcmp
  else if cstrIs b o "sol_sha256" then sysSha256
  else if cstrIs b o "sol_keccak256" then sysKeccak
  else if cstrIs b o "sol_blake3" then sysBlake3
  else if cstrIs b o "sol_sha512" then sysSha512
  else if cstrIs b o "sol_big_mod_exp" then sysBigModExp
  else if cstrIs b o "sol_secp256k1_recover" then sysSecpRecover
  else if cstrIs b o "sol_curve_validate_point" then sysCurveValidate
  else if cstrIs b o "sol_curve_group_op" then sysCurveOp
  else if cstrIs b o "sol_curve_multiscalar_mul" then sysCurveMsm
  else if cstrIs b o "sol_curve_decompress" then sysCurveDecompress
  else if cstrIs b o "sol_curve_pairing_map" then sysCurvePairing
  else if cstrIs b o "sol_poseidon" then sysPoseidon
  else if cstrIs b o "sol_alloc_free_" then sysAllocFree
  else if cstrIs b o "sol_alt_bn128_group_op" then sysBn128
  else if cstrIs b o "sol_alt_bn128_compression" then sysBn128Convert
  else if cstrIs b o "sol_get_clock_sysvar" then sysClock
  else if cstrIs b o "abort" then sysAbort
  else if cstrIs b o "sol_panic_" then sysPanic
  else if cstrIs b o "sol_log_compute_units_" then sysLogUnits
  else if cstrIs b o "sol_invoke_signed_c" then sysInvoke
  else if cstrIs b o "sol_invoke_signed_rust" then sysInvokeRust
  else if cstrIs b o "sol_log_data" then sysLogData
  else if cstrIs b o "sol_remaining_compute_units" then sysRemaining
  else if cstrIs b o "sol_get_epoch_schedule_sysvar" then sysEpochSchedule
  else if cstrIs b o "sol_get_epoch_rewards_sysvar" then sysEpochRewards
  else if cstrIs b o "sol_get_last_restart_slot" then sysLastRestart
  else if cstrIs b o "sol_get_epoch_stake" then sysEpochStake
  else if cstrIs b o "sol_get_rent_sysvar" then sysRent
  else if cstrIs b o "sol_set_return_data" then sysSetReturn
  else if cstrIs b o "sol_get_return_data" then sysGetReturn
  else if cstrIs b o "sol_get_stack_height" then sysStackHeight
  else if cstrIs b o "sol_get_sysvar" then sysGetSysvar
  else if cstrIs b o "sol_try_find_program_address" then sysFindAddress
  else if cstrIs b o "sol_create_program_address" then sysCreateAddress
  else if cstrIs b o "sol_get_processed_sibling_instruction" then sysSibling
  else sysUnknown

/-- `mem` with the low `size` bytes of `v` written at `idx`, least significant first; unchanged if they do
not all lie inside it. -/
def storeAt (mem : ByteArray) (idx size : Nat) (v : UInt64) : ByteArray :=
  if h : idx > mem.size ∨ size > mem.size - idx then mem
  else if h8 : size = 8 then Fast.put64 mem idx v
  else if h4 : size = 4 then Fast.put32 mem idx v
  else if h2 : size = 2 then Fast.put16 mem idx v
  else if h1 : size = 1 then mem.set idx v.toUInt8 (by omega)
  else Id.run do
    let mut m := mem
    for i in [0:size] do
      if hi : idx + i < m.size then
        m := m.set (idx + i) (v >>> (8 * i).toUInt64).toUInt8 hi
    return m

/-- `b` with the bytes from `at_ + low` up to `at_ + high` set to `v`; unchanged if they do not all lie
inside it. -/
def fill (b : ByteArray) (at_ low high : Nat) (v : UInt8) : ByteArray := Id.run do
  if at_ > b.size || high > b.size - at_ then
    return b
  let mut out := b
  for k in [low:high] do
    if hk : at_ + k < out.size then
      out := out.set (at_ + k) v hk
  return out

/-- A loaded program. `syscalls[pc]` is the system call made by the `call`
instruction at `pc` (or 0) and `calls[pc]` the function it calls by symbol
(as target + 1, or 0). The program's read-only memory is `elf`: the byte
at `roFile + x - roLow` is readable at address `programStart + x` for `x`
in `[roLow, roHigh)`. For sBPF v3 that is the file itself; for v0 to v2,
the relocated read-only sections laid out at their addresses (`parseWith`),
with `textOff` where `.text` lies in it. -/
structure Program where
  elf : ByteArray
  textOff : Nat
  count : Nat
  roLow : Nat
  roHigh : Nat
  entry : Nat
  syscalls : Array UInt64
  calls : Array UInt64
  error : String
  /-- How many bytes of heap this run of the program has (a transaction can ask for more than the default). -/
  heap : Nat
  /-- The sBPF version the program was compiled for, 0 to 3. -/
  version : Nat
  /-- The file offset that the read-only address `programStart + roLow` maps to. -/
  roFile : Nat
  /-- The address of the first instruction, for calls through a register. -/
  textAddr : UInt64
  /-- Which 4 GiB region of the address space the constants are in: 1, or 0 from sBPF v3. -/
  roRegion : UInt64
  /-- The first slot in which the program can be called: the one after it was deployed or upgraded. -/
  since : UInt64
  /-- a program of the first loader: it is given its accounts packed, with no room to grow and nothing aligned -/
  packed : Bool
  /-- For a program whose code is kept in a second account: that account's size (0 if it is gone). A
  transaction is charged for it against the amount of data it may load. -/
  holderSize : Nat
  /-- The instructions, eight bytes each, as words: read once here so that running one costs one lookup. -/
  code : Array UInt64
  /-- No instruction names a register above 10 (so running one need not check). -/
  tidy : Bool
  /-- Where the way into the program's machine code is (`Solana.Jit`), or 0 if it has none. -/
  native : UInt64
  /-- For each instruction, whether a jump or call goes there (`Jit.starts`): where runs end. -/
  starts : ByteArray
  /-- How many times the program has run since it was loaded (`settled`: never to be translated). -/
  uses : Nat
  /-- Which native handler the program's file has (`handlerOf`): 1 for the p-token build at the Token program's
  address (`Solana.TokenNative`), 0 for none. -/
  handler : UInt64
  deriving Inhabited

/-- The `count` instructions at `textOff`, each as one little-endian word. -/
def instructionWords (elf : ByteArray) (textOff count : Nat) : Array UInt64 := Id.run do
  let mut code : Array UInt64 := Array.emptyWithCapacity count
  for i in [0:count] do
    code := code.push (Wire.u64 elf (textOff + 8 * i))
  return code

def tidyWords (code : Array UInt64) : Bool := Id.run do
  for word in code do
    if (word >>> 8) &&& 15 > 10 || (word >>> 12) &&& 15 > 10 then
      return false
  return true

def Program.failed (elf : ByteArray) (why : String) : Program :=
  ⟨elf, 0, 0, 0, 0, 0, Array.emptyWithCapacity 0, Array.emptyWithCapacity 0, why, 32768, 0, 0, 0, 1, 0, false, 0, Array.emptyWithCapacity 0, false, 0, ByteArray.empty, 0, 0⟩

/-- What a program registered without its code being read (`Program.deferred`) says as its error. -/
def deferredError : String := "deferred: not read yet"

/-- A program registered only as far as which version it is (`since`, `holderSize`: what the executor tells
its workers' code apart by, `Parallel.versionOf`), its code not read, parsed nor verified: the executor's, when
its workers run the transactions (`Bank.withProgramStubs`). It is read before a transaction run here calls it
(`Bank.readStubs`). -/
def Program.deferred (since : UInt64) (holderSize : Nat) (packed : Bool) : Program :=
  { Program.failed ByteArray.empty deferredError with since := since, holderSize := holderSize, packed := packed }

/-- Whether `p` was registered only as a version (`Program.deferred`). A program with code is not: only one
without is asked its error. -/
def Program.isDeferred (p : Program) : Bool := p.code.size == 0 && p.error == deferredError

-- ----------------------------------------------------------------- the verifier
--
-- Before a program is deployed, and whenever one is loaded from its account,
-- Agave checks its instructions (`RequisiteVerifier` of solana-sbpf 0.23) and
-- refuses the program if one fails. What each opcode must satisfy:
-- 0, it is not an instruction of the version; 1, nothing more; 2, nothing more,
-- and it is a store (so it may name r10, the address it writes through);
-- 3, its second slot has opcode 0 (a 64-bit constant); 4, its constant is not 0
-- (a quotient or remainder); 5 and 6, its constant shift is below 32 or 64;
-- 7, its width is 16, 32 or 64 (a byte swap); 8, it jumps inside the code and
-- not into a constant's second slot; 9, it calls through register 0 to 9.

/-- The rule for a 32-bit arithmetic opcode (class 4; v2 puts its loads here). -/
def rule32 (op : UInt64) (reg v2 : Bool) : Nat :=
  if op == 0x00 || op == 0x10 || op == 0x40 || op == 0x50 || op == 0xa0 || op == 0xb0 then 1
  else if op == 0x60 || op == 0x70 || op == 0xc0 then (if reg then 1 else 5)
  else if op == 0x20 then (if v2 then (if reg then 1 else 0) else 1)
  else if op == 0x30 || op == 0x90 then (if v2 then (if reg then 1 else 0) else if reg then 1 else 4)
  else if op == 0x80 then (if v2 then (if reg then 1 else 0) else if reg then 0 else 1)
  else if op == 0xd0 then (if reg || !v2 then 7 else 0)
  else 0

/-- The rule for a 64-bit arithmetic opcode (class 7; v2 puts its stores here). -/
def rule64 (op : UInt64) (reg v2 : Bool) : Nat :=
  if op == 0x00 || op == 0x10 || op == 0x40 || op == 0x50 || op == 0xa0 || op == 0xb0 then 1
  else if op == 0x60 || op == 0x70 || op == 0xc0 then (if reg then 1 else 6)
  else if op == 0x20 || op == 0x30 || op == 0x80 || op == 0x90 then
    if v2 then 2
    else if op == 0x20 then 1
    else if op == 0x80 then (if reg then 0 else 1)
    else if reg then 1 else 4
  else if op == 0xf0 then (if v2 && !reg then 1 else 0)
  else 0

/-- The rule for a jump, a call or an exit (class 5). -/
def ruleJump (opc op : UInt64) : Nat :=
  if opc == 0x05 then 8
  else if opc == 0x85 || opc == 0x95 then 1
  else if opc == 0x8d then 9
  else if op == 0x00 || op == 0x80 || op == 0x90 || op == 0xe0 || op == 0xf0 then 0
  else 8

/-- The rule for class 6: v2's products and quotients, v3's 32-bit jumps, nothing before. -/
def ruleSix (op : UInt64) (reg : Bool) (version : Nat) : Nat :=
  if version == 2 then
    if op == 0x80 || op == 0x90 || op == 0x30 || op == 0xb0 then 1
    else if op == 0x40 || op == 0x50 || op == 0x60 || op == 0x70 || op == 0xc0 || op == 0xd0 || op == 0xe0
      || op == 0xf0 then (if reg then 1 else 4)
    else 0
  else if version >= 3 then
    if op == 0x00 || op == 0x80 || op == 0x90 || op == 0xe0 || op == 0xf0 then 0 else 8
  else 0

/-- What the verifier asks of opcode `opc` under sBPF `version` (the numbers above). -/
def opcodeRule (opc : UInt64) (version : Nat) : Nat :=
  let v2 := version == 2
  let cls := opc &&& 7
  let op := opc &&& 0xf0
  let reg := opc &&& 8 != 0
  if cls == 0 then (if opc == 0x18 && !v2 then 3 else 0)
  else if cls == 1 || cls == 2 || cls == 3 then
    -- the loads and stores of v0, v1 and v3
    if v2 || opc &&& 0xe0 != 0x60 then 0 else if cls == 1 then 1 else 2
  else if cls == 4 then rule32 op reg v2
  else if cls == 5 then ruleJump opc op
  else if cls == 6 then ruleSix op reg version
  else rule64 op reg v2

/-- Agave's check of a program's instructions: "" if they pass, else the first that does not, and why. -/
def verifyCode (code : Array UInt64) (version : Nat) : String := Id.run do
  if code.size == 0 then
    return "no instructions"
  -- (v1 and v2 let a function move r10, the frame pointer, by a multiple of 64)
  let bump := version == 1 || version == 2
  let mut second := false
  for hi : i in [0:code.size] do
    if second then
      second := false
    else
      let word := code[i]'(hi.upper)
      let opc := word &&& 0xff
      let dst := (word >>> 8) &&& 15
      let src := (word >>> 12) &&& 15
      let imm := word >>> 32
      let rule := opcodeRule opc version
      if rule == 0 then
        return s!"unknown opcode {opc} at instruction {i}"
      if rule == 3 then
        if h : i + 1 < code.size then
          if code[i + 1] &&& 0xff != 0 then
            return s!"a 64-bit constant without its second slot at instruction {i}"
        else
          return "a 64-bit constant in the last slot"
        second := true
      else if rule == 4 && imm == 0 then
        return s!"division by the constant 0 at instruction {i}"
      else if (rule == 5 && imm >= 32) || (rule == 6 && imm >= 64) then
        return s!"a shift out of range at instruction {i}"
      else if rule == 7 && imm != 16 && imm != 32 && imm != 64 then
        return s!"a byte swap of an unsupported width at instruction {i}"
      else if rule == 8 then
        -- the target: i + 1 + the offset, a signed 16-bit number
        let off := ((word >>> 16) &&& 0xffff).toNat
        let reach := i + 1 + off
        let target := if off >= 0x8000 then reach - 0x10000 else reach
        if (off >= 0x8000 && reach < 0x10000) || target >= code.size then
          return s!"a jump out of the code at instruction {i}"
        if h : target < code.size then
          if code[target] &&& 0xff == 0 then
            return s!"a jump into the second slot of a 64-bit constant at instruction {i}"
      else if rule == 9 then
        -- the register is named by the constant, as the source in v2, as the destination from v3
        let named := if version == 2 then src else if version >= 3 then dst else imm
        if named >= 10 then
          return s!"a call through an invalid register at instruction {i}"
      else if opc == 0x07 && dst == 10 && bump && imm &&& 63 != 0 then
        return s!"the frame pointer moved by other than a multiple of 64 at instruction {i}"
      if src > 10 then
        return s!"an invalid source register at instruction {i}"
      if dst == 10 && rule != 2 && !(bump && opc == 0x07) then
        return s!"a write to r10 at instruction {i}"
      if dst > 10 then
        return s!"an invalid destination register at instruction {i}"
  return ""

/-- `p`, unless the verifier refuses its instructions (`verifyCode`): then a program that failed to load. -/
def Program.verified (p : Program) : Program :=
  if p.error != "" then p
  else
    let why := verifyCode p.code p.version
    if why == "" then p else Program.failed p.elf why

/-- Where a section sits in the file, and the address it asks for. Size 0 means "absent". -/
structure Section where
  off : Nat
  size : Nat
  addr : UInt64

def findSection (elf : ByteArray) (shoff shnum strOff : Nat) (name : String) : Section := Id.run do
  for i in [0:shnum] do
    let h := shoff + 64 * i
    let nameOff := (Wire.u32 elf h).toNat
    if cstrIs elf (strOff + nameOff) name then
      let off := Wire.u64 elf (h + 24)
      let size := Wire.u64 elf (h + 32)
      -- lengths come from the file: check them before doing arithmetic with them
      if off > elf.size.toUInt64 || size > elf.size.toUInt64 || off.toNat + size.toNat > elf.size then
        return ⟨0, 0, 0⟩
      return ⟨off.toNat, size.toNat, Wire.u64 elf (h + 16)⟩
  return ⟨0, 0, 0⟩

/-- The 32-bit MurmurHash3 of a name. From sBPF v3 a program names a system
call by this hash, in the instruction itself, instead of by a symbol the
loader has to look up. -/
def murmur3 (b : ByteArray) : UInt64 := Id.run do
  let mask : UInt64 := 0xFFFFFFFF
  let mut h : UInt64 := 0
  let blocks := b.size / 4
  for i in [0:blocks] do
    let mut k := (Wire.u32 b (4 * i) * 0xcc9e2d51) &&& mask
    k := ((k <<< 15) ||| (k >>> 17)) &&& mask
    k := (k * 0x1b873593) &&& mask
    h := h ^^^ k
    h := ((h <<< 13) ||| (h >>> 19)) &&& mask
    h := (h * 5 + 0xe6546b64) &&& mask
  let mut k : UInt64 := 0
  let rest := b.size % 4
  for i in [0:rest] do
    k := k ||| (Wire.u8 b (4 * blocks + i) <<< (8 * i).toUInt64)
  if rest != 0 then
    k := (k * 0xcc9e2d51) &&& mask
    k := ((k <<< 15) ||| (k >>> 17)) &&& mask
    k := (k * 0x1b873593) &&& mask
    h := h ^^^ k
  h := h ^^^ b.size.toUInt64
  h := h ^^^ (h >>> 16)
  h := (h * 0x85ebca6b) &&& mask
  h := h ^^^ (h >>> 13)
  h := (h * 0xc2b2ae35) &&& mask
  return h ^^^ (h >>> 16)

def syscallNames : Array String := #["sol_log_", "sol_log_64_", "sol_log_pubkey", "sol_memcpy_", "sol_memmove_",
  "sol_memset_", "sol_memcmp_", "sol_sha256", "sol_get_clock_sysvar", "abort", "sol_panic_", "sol_log_compute_units_",
  "sol_invoke_signed_c", "sol_invoke_signed_rust", "sol_log_data", "sol_remaining_compute_units",
  "sol_get_epoch_schedule_sysvar", "sol_get_epoch_rewards_sysvar", "sol_get_last_restart_slot", "sol_get_epoch_stake",
  "sol_get_rent_sysvar", "sol_set_return_data", "sol_get_return_data", "sol_get_stack_height", "sol_get_sysvar",
  "sol_try_find_program_address", "sol_create_program_address", "sol_get_processed_sibling_instruction",
  "sol_keccak256", "sol_blake3", "sol_secp256k1_recover", "sol_curve_validate_point", "sol_curve_group_op",
  "sol_curve_multiscalar_mul", "sol_poseidon", "sol_alloc_free_", "sol_alt_bn128_group_op",
  "sol_alt_bn128_compression", "sol_curve_decompress", "sol_curve_pairing_map", "sol_sha512", "sol_big_mod_exp"]

/-- Every system call Agave's runtime registers (those above, and those this machine does not provide yet). -/
def allSyscallNames : Array String := #["sol_get_fees_sysvar"]

/-- The system call a hash names, or `sysUnknown`. -/
def syscallByHash (hash : UInt64) : UInt64 := Id.run do
  for name in syscallNames do
    let bytes := name.toUTF8
    if murmur3 bytes == hash then
      return syscallId (bytes.push 0) 0
  return sysUnknown

/-- The key under which Agave's loader registers a function of a program of sBPF v0 to v2 that starts
at instruction `pc` (`register_function_hashed_legacy`): the hash of `pc` written in 8 bytes. A call
instruction names the function by this key once the program is relocated. -/
def pcKey (pc : UInt64) : UInt64 := murmur3 (Wire.putU64 ByteArray.empty pc)

/-- The instruction whose key (`pcKey`) is `key`. For an instruction below 2³² the hash undoes step by
step (each step is invertible on 32 bits), so every key names exactly one instruction and two
functions never share a key. -/
def keyPc (key : UInt64) : UInt64 := Id.run do
  let mask : UInt64 := 0xFFFFFFFF
  let mut h := key &&& mask
  h := h ^^^ (h >>> 16)
  h := (h * 0x7ed1b41d) &&& mask
  h := h ^^^ (h >>> 13) ^^^ (h >>> 26)
  h := (h * 0xa5cb9243) &&& mask
  h := h ^^^ (h >>> 16)
  h := h ^^^ 8
  for _ in [0:2] do
    h := ((h - 0xe6546b64) * 0xcccccccd) &&& mask
    h := ((h >>> 13) ||| (h <<< 19)) &&& mask
  h := (h * 0x56ed309b) &&& mask
  h := ((h >>> 15) ||| (h <<< 17)) &&& mask
  return (h * 0xdee13bb1) &&& mask

/-- Loads an sBPF v3 program. Version 3 files are stricter and simpler than
the older ones. Program headers, in a fixed order and packed one after
another, say where the constants (optional) and the code are; nothing is
relocated; constants are addressed from 0 and code from `programStart`; and
a call instruction says in its source field whether it calls a function
(by relative offset) or a system call (by the hash of its name). -/
def loadStrict (elf : ByteArray) : Program := Id.run do
  let headers := (Wire.u16 elf 56).toNat
  -- (the identification bytes after the class, the header's version and size, and the machine, which
  -- for v3 must be 247, are checked as Agave's strict parser checks them)
  if elf.size < 64 + 56 || Wire.u64 elf 32 != 64 || Wire.u16 elf 54 != 56 || headers < 1 || 64 + 56 * headers >= elf.size
      || Wire.u16 elf 18 != 247 || Wire.u8 elf 4 != 2 || Wire.u8 elf 5 != 1 || Wire.u8 elf 6 != 1
      || Wire.u8 elf 7 != 0 || Wire.u8 elf 8 != 0 || Wire.u64 elf 8 >>> 8 != 0 || Wire.u32 elf 20 != 1
      || Wire.u16 elf 52 != 64 then
    return Program.failed elf "malformed sBPF v3 file header"
  -- the first header describes constants if it is marked read-only; otherwise there are none
  let constants := Wire.u32 elf (64 + 4) == 4
  if constants && headers < 2 then
    return Program.failed elf "malformed sBPF v3 file header"
  let mut expected := (64 + 56 * headers).toUInt64
  for k in [0:(if constants then 2 else 1)] do
    let h := 64 + 56 * k
    let code := k == 1 || !constants
    let offset := Wire.u64 elf (h + 8)
    let size := Wire.u64 elf (h + 32)
    let address := if code then programStart else 0
    if Wire.u32 elf h != 1 || Wire.u32 elf (h + 4) != (if code then 1 else 4) || offset != expected
        || offset >= elf.size.toUInt64 || offset % 8 != 0 || Wire.u64 elf (h + 16) != address
        || Wire.u64 elf (h + 24) != address || size != Wire.u64 elf (h + 40)
        || size > elf.size.toUInt64 - offset || size % 8 != 0 then
      return Program.failed elf "malformed sBPF v3 program header"
    expected := expected + size
  let codeHeader := if constants then 64 + 56 else 64
  -- (the headers were found to lie inside the file; `min` makes that visible)
  let textOff := min (Wire.u64 elf (codeHeader + 8)).toNat elf.size
  let count := min ((Wire.u64 elf (codeHeader + 32)).toNat / 8) (elf.size / 8)
  let roOff := min (if constants then (Wire.u64 elf (64 + 8)).toNat else 0) elf.size
  let roSize := if constants then (Wire.u64 elf (64 + 32)).toNat else 0
  let entry := Wire.u64 elf 24
  if entry < programStart || (entry - programStart) % 8 != 0 || (entry - programStart) / 8 >= count.toUInt64 then
    return Program.failed elf "entry point is outside the code"
  let mut syscalls := Vector.replicate count (0 : UInt64)
  for hp : pc in [0:count] do
    let o := textOff + 8 * pc
    if Wire.u8 elf o == 0x85 && Wire.u8 elf (o + 1) >>> 4 == 0 then
      let id := syscallByHash (Wire.u32 elf (o + 4))
      if id == sysUnknown then
        -- say which: by name if it is one of the runtime's, by its hash otherwise
        let mut which := s!"with hash {Wire.u32 elf (o + 4)}"
        for name in allSyscallNames do
          if murmur3 name.toUTF8 == Wire.u32 elf (o + 4) then
            which := name
        -- (not an error until the call is made: programs import calls they do not always use)
        if which.length > 60 then
          return Program.failed elf s!"the program makes a system call this machine does not provide ({which})"
        -- remembered by its hash, so that a call to it can say which it was
        syscalls := syscalls.set pc (0x100000000 + Wire.u32 elf (o + 4)) hp.upper
      else
        syscalls := syscalls.set pc id hp.upper
  let code := instructionWords elf textOff count
  return ⟨elf, textOff, count, 0, roSize, ((entry - programStart) / 8).toNat, syscalls.toArray, Array.replicate count 0, "", 32768,
    3, roOff, programStart, 0, 0, false, 0, code, tidyWords code, 0, ByteArray.empty, 0, 0⟩

-- --------------------------------------------------------- the file's structure
--
-- Agave reads a file of sBPF v0 to v2 with its own ELF parser (`Elf64::parse`
-- in solana-sbpf 0.23) and then checks it (`Executable::validate`). Either
-- refuses a file whose header, tables or sections are malformed, and it finds
-- the relocations and the dynamic symbols through the dynamic table, not by
-- section name.

/-- Whether `a + b` overflows 64 bits, which Agave's parser treats as an error. -/
def overflows (a b : UInt64) : Bool := a + b < a

/-- Whether the ranges `[a, b)` and `[c, d)` do not overlap. -/
def apart (a b c d : UInt64) : Bool := b <= c || d <= a

/-- Whether a table of `size` bytes, in entries of `unit` bytes, at `off` lies in `elf` at an offset that
is a multiple of 8 (a file is read from memory aligned to 16, and its tables must be aligned to 8). -/
def tableFits (elf : ByteArray) (off size unit : UInt64) : Bool :=
  size % unit == 0 && !(overflows off size) && off + size <= elf.size.toUInt64 && off % 8 == 0

/-- The length of the string at `at_` in the string table whose section header is at `h`: it must end
with a zero byte within `most` bytes and within the table (`get_string_in_section`). `most` if it does not. -/
def nameLength (elf : ByteArray) (h : Nat) (at_ most : UInt64) : UInt64 := Id.run do
  if Wire.u32 elf (h + 4) != 3 then
    return most
  let off := Wire.u64 elf (h + 24)
  let size := Wire.u64 elf (h + 32)
  if overflows off at_ || overflows off size || overflows (off + at_) most then
    return most
  let start := off + at_
  let stop := min (off + size) (start + most)
  if start > stop || stop > elf.size.toUInt64 then
    return most
  for i in [start.toNat:stop.toNat] do
    if Wire.u8 elf i == 0 then
      return i.toUInt64 - start
  return most

/-- Whether the bytes at `o` begin with `prefix`. -/
def prefixIs (b : ByteArray) (o : Nat) (pre : String) : Bool :=
  let p := pre.toUTF8
  o <= b.size && Wire.eqAt b o p 0 p.size

/-- What the parser finds in a file of sBPF v0 to v2: why it refuses it, or where the relocations (DT_REL)
and the dynamic symbols (DT_SYMTAB) are, as a file offset and a count (0 if there are none), and the
section headers of `.dynstr` (0 if none) and `.text`. -/
structure Elf where
  error : String
  relOff : Nat
  relCount : Nat
  symOff : Nat
  symCount : Nat
  dynstr : Nat
  text : Nat

def Elf.refused (why : String) : Elf := ⟨why, 0, 0, 0, 0, 0, 0⟩

/-- The number, plus 1, of the first section whose address is `addr`; 0 if there is none. -/
def sectionAt (elf : ByteArray) (shoff shnum : Nat) (addr : UInt64) : Nat := Id.run do
  for i in [0:shnum] do
    if Wire.u64 elf (shoff + 64 * i + 16) == addr then
      return i + 1
  return 0

/-- The checks of `Elf64::parse` and `Executable::validate`, in the order Agave makes them. (Every sum of
two fields of the file is made in 64 bits and checked for overflow, as Agave's parser checks it.) -/
def readElf (elf : ByteArray) : Elf := Id.run do
  let len := elf.size.toUInt64
  if elf.size < 64 then
    return Elf.refused "the file is shorter than an ELF header"
  if Wire.u32 elf 0 != 0x464c457f || Wire.u8 elf 4 != 2 || Wire.u8 elf 5 != 1 || Wire.u8 elf 6 != 1
      || Wire.u32 elf 20 != 1 || Wire.u16 elf 52 != 64 || Wire.u16 elf 54 != 56 || Wire.u16 elf 58 != 64
      || Wire.u16 elf 62 >= Wire.u16 elf 60 then
    return Elf.refused "invalid file header"
  let phoff := Wire.u64 elf 32
  -- (counts of 16 bits, and below offsets already found to lie inside the file: `min` makes both visible)
  let phnum := min (Wire.u16 elf 56).toNat 65535
  if overflows phoff (56 * phnum).toUInt64 || !(apart 0 64 phoff (phoff + (56 * phnum).toUInt64))
      || !(tableFits elf phoff (56 * phnum).toUInt64 56) then
    return Elf.refused "invalid program header table"
  let phEnd := phoff + (56 * phnum).toUInt64
  let shoff := Wire.u64 elf 40
  let shnum := min (Wire.u16 elf 60).toNat 65535
  if overflows shoff (64 * shnum).toUInt64 || !(apart 0 64 shoff (shoff + (64 * shnum).toUInt64))
      || !(apart phoff phEnd shoff (shoff + (64 * shnum).toUInt64)) || !(tableFits elf shoff (64 * shnum).toUInt64 64) then
    return Elf.refused "invalid section header table"
  let shEnd := shoff + (64 * shnum).toUInt64
  -- (both tables now lie inside the file)
  let ph := min phoff.toNat elf.size
  let sh := min shoff.toNat elf.size
  if Wire.u32 elf (sh + 4) != 0 then
    return Elf.refused "the first section is not the null section"
  -- the loaded segments: in ascending order of address, and inside the file
  let mut vaddr : UInt64 := 0
  for i in [0:phnum] do
    let h := ph + 56 * i
    if Wire.u32 elf h == 1 then
      if Wire.u64 elf (h + 16) < vaddr then
        return Elf.refused "segments out of order"
      if overflows (Wire.u64 elf (h + 8)) (Wire.u64 elf (h + 32)) || Wire.u64 elf (h + 8) + Wire.u64 elf (h + 32) > len then
        return Elf.refused "a segment outside the file"
      vaddr := Wire.u64 elf (h + 16)
  -- the sections that have contents: apart from the headers, in order, inside the file
  let mut reached : UInt64 := 0
  for i in [0:shnum] do
    let h := sh + 64 * i
    if Wire.u32 elf (h + 4) != 8 then
      let start := Wire.u64 elf (h + 24)
      let size := Wire.u64 elf (h + 32)
      if overflows start size then
        return Elf.refused "a section past the end of the address space"
      let stop := start + size
      if !(apart start stop 0 64) || !(apart start stop phoff phEnd) || !(apart start stop shoff shEnd) then
        return Elf.refused "a section overlaps the headers"
      if start < reached then
        return Elf.refused "sections out of order"
      reached := stop
      if stop > len then
        return Elf.refused "a section outside the file"
  -- every section's name: a string of at most 15 bytes in the name table; one .symtab, .strtab, .dynstr at most
  let shstrndx := min (Wire.u16 elf 62).toNat 65535
  if shstrndx == 0 then
    return Elf.refused "no section name table"
  let names := sh + 64 * shstrndx
  for i in [0:shnum] do
    if nameLength elf names (Wire.u32 elf (sh + 64 * i)) 16 == 16 then
      return Elf.refused "a section name that is not a string of at most 15 bytes"
  -- (so every name lies inside the file, at the table's offset plus the section's)
  let namesOff := min (Wire.u64 elf (names + 24)).toNat elf.size
  let mut symtab := false
  let mut strtab := false
  let mut dynstr := 0
  for i in [0:shnum] do
    let h := sh + 64 * i
    let at_ := namesOff + min (Wire.u32 elf h).toNat elf.size
    if cstrIs elf at_ ".symtab" then
      if symtab then
        return Elf.refused "two .symtab sections"
      symtab := true
    else if cstrIs elf at_ ".strtab" then
      if strtab then
        return Elf.refused "two .strtab sections"
      strtab := true
    else if cstrIs elf at_ ".dynstr" then
      if dynstr != 0 then
        return Elf.refused "two .dynstr sections"
      dynstr := h
  -- the dynamic table: the first PT_DYNAMIC segment if it is a table, else the first SHT_DYNAMIC section
  let mut dynOff := 0
  let mut dynSize := 0
  let mut haveTable := false
  let mut segment := false
  for i in [0:phnum] do
    let h := ph + 56 * i
    if !segment && Wire.u32 elf h == 2 then
      segment := true
      if tableFits elf (Wire.u64 elf (h + 8)) (Wire.u64 elf (h + 32)) 16 then
        dynOff := min (Wire.u64 elf (h + 8)).toNat elf.size
        dynSize := min (Wire.u64 elf (h + 32)).toNat elf.size
        haveTable := true
  if !haveTable then
    for i in [0:shnum] do
      let h := sh + 64 * i
      if !haveTable && Wire.u32 elf (h + 4) == 6 then
        if !(tableFits elf (Wire.u64 elf (h + 24)) (Wire.u64 elf (h + 32)) 16) then
          return Elf.refused "invalid dynamic section"
        dynOff := min (Wire.u64 elf (h + 24)).toNat elf.size
        dynSize := min (Wire.u64 elf (h + 32)).toNat elf.size
        haveTable := true
  let mut rel : UInt64 := 0
  let mut relSize : UInt64 := 0
  let mut relEntry : UInt64 := 0
  let mut symAddr : UInt64 := 0
  let table := min dynOff elf.size
  for k in [0:min dynSize elf.size / 16] do
    let tag := Wire.u64 elf (table + 16 * k)
    if tag == 0 then
      break
    let value := Wire.u64 elf (table + 16 * k + 8)
    if tag == 17 then rel := value
    else if tag == 18 then relSize := value
    else if tag == 19 then relEntry := value
    else if tag == 6 then symAddr := value
  -- the relocations: at the file offset of address DT_REL, found through the first segment that holds
  -- that address, else through a section at that very address
  let mut relOff := 0
  let mut relCount := 0
  if rel != 0 then
    if relEntry != 16 || relSize == 0 then
      return Elf.refused "invalid relocation table"
    let mut located := false
    let mut at_ : UInt64 := 0
    for i in [0:phnum] do
      let h := ph + 56 * i
      if !located then
        let start := Wire.u64 elf (h + 16)
        let size := Wire.u64 elf (h + 40)
        if overflows start size then
          return Elf.refused "a segment past the end of the address space"
        if rel >= start && rel < start + size then
          if overflows (rel - start) (Wire.u64 elf (h + 8)) then
            return Elf.refused "invalid relocation table"
          at_ := rel - start + Wire.u64 elf (h + 8)
          located := true
    if !located then
      let n := min (sectionAt elf sh shnum rel) shnum
      if n == 0 then
        return Elf.refused "invalid relocation table"
      at_ := Wire.u64 elf (sh + 64 * (n - 1) + 24)
    if !(tableFits elf at_ relSize 16) then
      return Elf.refused "invalid relocation table"
    relOff := at_.toNat
    relCount := (relSize / 16).toNat
  -- the dynamic symbols: the section at address DT_SYMTAB
  let mut symOff := 0
  let mut symCount := 0
  if symAddr != 0 then
    let n := min (sectionAt elf sh shnum symAddr) shnum
    if n == 0 then
      return Elf.refused "invalid dynamic symbol table"
    let h := sh + 64 * (n - 1)
    if Wire.u32 elf (h + 4) != 2 && Wire.u32 elf (h + 4) != 11 then
      return Elf.refused "the dynamic symbols are not a symbol table"
    if !(tableFits elf (Wire.u64 elf (h + 24)) (Wire.u64 elf (h + 32)) 24) then
      return Elf.refused "invalid dynamic symbol table"
    symOff := (Wire.u64 elf (h + 24)).toNat
    symCount := (Wire.u64 elf (h + 32) / 24).toNat
  -- Executable::validate
  let machine := Wire.u16 elf 18
  if Wire.u8 elf 7 != 0 || (machine != 247 && machine != 263) || Wire.u16 elf 16 != 3 then
    return Elf.refused "not an sBPF shared object (operating system ABI, machine or file type)"
  let mut texts := 0
  let mut text := 0
  for i in [0:shnum] do
    let h := sh + 64 * i
    let at_ := namesOff + min (Wire.u32 elf h).toNat elf.size
    if cstrIs elf at_ ".text" then
      texts := texts + 1
      if text == 0 then
        text := h
    let writable := Wire.u64 elf (h + 8) &&& 3 == 3
    if prefixIs elf at_ ".bss" || (writable && prefixIs elf at_ ".data" && !(prefixIs elf at_ ".data.rel")) then
      return Elf.refused "a writable section"
  if texts != 1 then
    return Elf.refused "not exactly one .text section"
  for i in [0:shnum] do
    let h := sh + 64 * i
    if overflows (Wire.u64 elf (h + 24)) (Wire.u64 elf (h + 32)) || Wire.u64 elf (h + 24) + Wire.u64 elf (h + 32) > len then
      return Elf.refused "a section outside the file"
  let entry := Wire.u64 elf 24
  let textAddr := Wire.u64 elf (min text elf.size + 16)
  let textSize := Wire.u64 elf (min text elf.size + 32)
  -- (the end of .text's addresses, at most 2⁶⁴ - 1)
  let textEnd := if overflows textAddr textSize then 0xFFFFFFFFFFFFFFFF else textAddr + textSize
  if entry < textAddr || entry >= textEnd then
    return Elf.refused "the entry point is outside .text"
  return ⟨"", relOff, relCount, symOff, symCount, dynstr, text⟩

/-- Parses and relocates an sBPF ELF file as written by Solana toolchains. Versions 0 to 2 share
this loader; version 3 has its own. `registry` is, when the program is being deployed, the hashes of
the system calls it may name (`Features.deployRegistry`), and `none` when a deployed program is loaded:
Agave refuses to deploy a program that names any other, but runs one deployed before (a call to a
system call it lacks fails when it is made). -/
def parseWith (image : ByteArray) (registry : Option (Array UInt64)) : Program := Id.run do
  let mut elf := image
  if elf.size < 64 || Wire.u32 elf 0 != 0x464c457f then
    return Program.failed elf "not an ELF file"
  let machine := Wire.u16 elf 18
  if Wire.u8 elf 4 != 2 || (machine != 247 && machine != 263) then
    return Program.failed elf "not a 64-bit sBPF program"
  let version := Wire.u32 elf 48
  if version > 3 then
    return Program.failed elf "unknown sBPF version (e_flags is more than 3)"
  if version == 3 then
    return loadStrict elf
  let checked := readElf elf
  if checked.error != "" then
    return Program.failed elf checked.error
  let shoff64 := Wire.u64 elf 40
  let shnum := (Wire.u16 elf 60).toNat
  let shstrndx := (Wire.u16 elf 62).toNat
  if shoff64 > elf.size.toUInt64 || shoff64.toNat + 64 * shnum > elf.size || shstrndx >= shnum then
    return Program.failed elf "malformed section table"
  let shoff := shoff64.toNat
  let strOff64 := Wire.u64 elf (shoff + 64 * shstrndx + 24)
  if strOff64 > elf.size.toUInt64 then
    return Program.failed elf "malformed section name table"
  let strOff := strOff64.toNat
  let text := findSection elf shoff shnum strOff ".text"
  -- (a .text that takes no room in the file has no instructions, which the verifier refuses)
  if text.size == 0 || text.size % 8 != 0 || Wire.u32 elf (min checked.text elf.size + 4) == 8 then
    return Program.failed elf "no .text section"
  if text.off > elf.size || text.size > elf.size - text.off then
    return Program.failed elf "the .text section is not inside the file"
  -- the code must lie below the stack in the address space
  if text.addr > programStart then
    return Program.failed elf "the .text section's address is too high"
  let count := text.size / 8
  let entryAddr := Wire.u64 elf 24
  if entryAddr < text.addr || entryAddr >= text.addr + text.size.toUInt64 || (entryAddr - text.addr) % 8 != 0 then
    return Program.failed elf "entry point is outside .text"
  let entry := (entryAddr - text.addr) / 8
  let len := elf.size.toUInt64
  -- Relocation (`Executable::relocate`), in Agave's order. The functions it registers, by first
  -- instruction: a call names one by its key (`pcKey`) once the program is relocated.
  let mut known := Array.replicate count false
  -- 1. every call by relative offset: it must land in the code, and its target is registered
  for pc in [0:count] do
    let o := text.off + 8 * pc
    if Wire.u8 elf o == 0x85 && Wire.u32 elf (o + 4) != 0xFFFFFFFF then
      let target := pc.toUInt64 + 1 + sext32 (Wire.u32 elf (o + 4))
      if target >= count.toUInt64 then
        return Program.failed elf "a call outside the code"
      if h : target.toNat < known.size then
        known := known.set target.toNat true h
      elf := storeAt elf (o + 4) 4 (pcKey target)
  -- 2. the relocations the dynamic table lists, read (with the symbols and their names) from the file
  -- as it was, and applied to the file being relocated
  let relOff := min checked.relOff elf.size
  let symOff := min checked.symOff elf.size
  let symCount := min checked.symCount elf.size
  let dynstr := min checked.dynstr elf.size
  let textEnd := text.addr + text.size.toUInt64
  let entryHash := murmur3 "entrypoint".toUTF8
  -- (the function a symbol named "entrypoint" registers, plus 1: its key is the hash of that name)
  let mut named : UInt64 := 0
  for i in [0:min checked.relCount elf.size] do
    let r := relOff + 16 * i
    let at_ := Wire.u64 image r
    let kind := Wire.u64 image (r + 8) &&& 0xFFFFFFFF
    let sym := Wire.u64 image (r + 8) >>> 32
    let symAt := symOff + 24 * min sym.toNat symCount
    let site := min at_.toNat elf.size
    -- (a two-slot instruction's halves are 8 bytes apart; a relocation outside the file is refused)
    let pair := !(overflows at_ 16) && at_ + 16 <= len
    let word := !(overflows at_ 8) && at_ + 8 <= len
    if kind == 1 then
      -- R_BPF_64_64: a symbol's address plus the constant, loaded by a two-slot instruction
      if !pair || sym >= symCount.toUInt64 then
        return Program.failed elf "invalid relocation"
      let value := Wire.u64 image (symAt + 8)
      let addend := Wire.u32 elf (site + 4)
      let va := if overflows value addend then 0xFFFFFFFFFFFFFFFF else value + addend
      let moved := if va < programStart then va + programStart else va
      elf := storeAt elf (site + 4) 4 moved
      elf := storeAt elf (site + 12) 4 (moved >>> 32)
    else if kind == 8 then
      -- R_BPF_64_RELATIVE: an address to move into the program's region
      if at_ >= text.off.toUInt64 && at_ < text.off.toUInt64 + text.size.toUInt64 then
        if !pair then
          return Program.failed elf "invalid relocation"
        let va := Wire.u32 elf (site + 4) ||| (Wire.u32 elf (site + 12) <<< 32)
        if va == 0 then
          return Program.failed elf "a relocation to address 0"
        let moved := if va < programStart then va + programStart else va
        elf := storeAt elf (site + 4) 4 moved
        elf := storeAt elf (site + 12) 4 (moved >>> 32)
      else
        if !word then
          return Program.failed elf "invalid relocation"
        elf := storeAt elf site 8 (programStart + Wire.u32 elf (site + 4))
    else if kind == 10 then
      -- R_BPF_64_32: a call by name, to a function of the program (a symbol of type function with an
      -- address) or else to a system call
      if sym >= symCount.toUInt64 || dynstr == 0 then
        return Program.failed elf "a relocation names an unknown symbol"
      let nameAt := Wire.u32 image symAt
      let length := nameLength image dynstr nameAt 64
      if length == 64 then
        return Program.failed elf "a relocation names an unknown symbol"
      -- (the name was found to lie inside the file)
      let start := min (Wire.u64 image (dynstr + 24) + nameAt).toNat elf.size
      let name := image.extract start (start + length.toNat)
      let value := Wire.u64 image (symAt + 8)
      let mut key : UInt64 := 0
      if Wire.u8 image (symAt + 4) &&& 15 == 2 && value != 0 then
        if value < text.addr || value >= textEnd then
          return Program.failed elf "a call to a function outside .text"
        let target := (value - text.addr) / 8
        if length == 10 && cstrIs image start "entrypoint" then
          if named != 0 && named != target + 1 then
            return Program.failed elf "two functions named entrypoint"
          named := target + 1
          key := entryHash
        else
          if h : target.toNat < known.size then
            known := known.set target.toNat true h
          key := pcKey target
      else
        key := murmur3 name
        match registry with
        | some hashes =>
          let mut offered := false
          for hash in hashes do
            if hash == key then
              offered := true
          if !offered then
            return Program.failed elf s!"the program names a system call that is not offered (with hash {key})"
        | none => pure ()
      if !word then
        return Program.failed elf "invalid relocation"
      elf := storeAt elf (site + 4) 4 key
    else
      return Program.failed elf "unknown relocation type"
  -- 3. what each call instruction calls, as the machine finds it by key when the call is made: a system
  -- call, else a function of the program (the entry point under "entrypoint"), else nothing, which
  -- fails when it is made (remembered by its key, as for sBPF v3)
  let mut table : Array (UInt64 × UInt64) := #[]
  for name in syscallNames do
    table := table.push (murmur3 name.toUTF8, syscallId (name.toUTF8.push 0) 0)
  let mut syscalls := Vector.replicate count (0 : UInt64)
  let mut calls := Vector.replicate count (0 : UInt64)
  for hp : pc in [0:count] do
    let o := text.off + 8 * pc
    if Wire.u8 elf o == 0x85 then
      let key := Wire.u32 elf (o + 4)
      let mut id := sysUnknown
      for entryOf in table do
        if entryOf.1 == key then
          id := entryOf.2
      let target := keyPc key
      if id != sysUnknown then
        syscalls := syscalls.set pc id hp.upper
      else if key == entryHash then
        calls := calls.set pc (entry + 1) hp.upper
      else if h : target.toNat < known.size then
        if known[target.toNat] then
          calls := calls.set pc (target + 1) hp.upper
        else
          syscalls := syscalls.set pc (0x100000000 + key) hp.upper
      else
        syscalls := syscalls.set pc (0x100000000 + key) hp.upper
  -- 4. what the program can read (`parse_ro_sections`): every section named .text, .rodata, .data.rel.ro
  -- or .eh_frame, as relocated, copied at its address into memory that is zeros from address 0 to the end
  -- of the highest. Each must lie below the stack, and that end inside the length of the file. A program
  -- being deployed must have each at its file offset, and none overlapping another.
  let deploying := registry.isSome
  let mut lowest : UInt64 := 0xFFFFFFFFFFFFFFFF
  let mut highest : UInt64 := 0
  let mut filled : UInt64 := 0
  for i in [0:min shnum 65535] do
    let h := shoff + 64 * i
    let at_ := strOff + (Wire.u32 image h).toNat
    if cstrIs image at_ ".text" || cstrIs image at_ ".rodata" || cstrIs image at_ ".data.rel.ro"
        || cstrIs image at_ ".eh_frame" then
      let addr := Wire.u64 image (h + 16)
      if (deploying && addr != Wire.u64 image (h + 24)) || addr > programStart then
        return Program.failed elf "a read-only section at an address it may not have"
      -- (a section that takes no room in the file brings no bytes)
      let size := if Wire.u32 image (h + 4) == 8 then 0 else Wire.u64 image (h + 32)
      lowest := min lowest addr
      highest := max highest (if overflows addr size then 0xFFFFFFFFFFFFFFFF else addr + size)
      filled := if overflows filled size then 0xFFFFFFFFFFFFFFFF else filled + size
  if deploying && (if overflows lowest filled then 0xFFFFFFFFFFFFFFFF else lowest + filled) > highest then
    return Program.failed elf "read-only sections that overlap"
  if highest > len then
    return Program.failed elf "read-only sections that end past the length of the file"
  let mut memory := Fast.pushZeros ByteArray.empty highest.toNat
  for i in [0:min shnum 65535] do
    let h := shoff + 64 * i
    let at_ := strOff + (Wire.u32 image h).toNat
    if Wire.u32 image (h + 4) != 8 && (cstrIs image at_ ".text" || cstrIs image at_ ".rodata"
        || cstrIs image at_ ".data.rel.ro" || cstrIs image at_ ".eh_frame") then
      -- (each lies inside the file, and its address and size inside the memory)
      let off := min (Wire.u64 image (h + 24)).toNat elf.size
      let size := min (Wire.u64 image (h + 32)).toNat elf.size
      memory := elf.copySlice off memory (min (Wire.u64 image (h + 16)).toNat elf.size) size
  -- the instructions run are those of the copy of .text in memory (`get_text_bytes`), which a section
  -- loaded after it may overlap
  let code := instructionWords memory (min text.addr.toNat elf.size) count
  return ⟨memory, min text.addr.toNat elf.size, count, 0, memory.size, entry.toNat, syscalls.toArray, calls.toArray, "",
    32768, version.toNat, 0, programStart + text.addr, 1, 0, false, 0, code, tidyWords code, 0, ByteArray.empty, 0, 0⟩

/-- SHA-256 of the p-token build at the Token program's address on mainnet (108,600 bytes; its program data
account `3gvYRKWyXRR9xKWe1ZjPhLY5ZJRN7KDB4rFZFGoJfFk2`): the one build `Solana.TokenNative` runs natively. -/
def pTokenHash : ByteArray := Base58.decode "9imgRGh8bS5gZEyPpSkFDUVcXnLu3fcahVQSHH7XJpte"
def pTokenSize : Nat := 108600

/-- Which native handler a program's file has (`Program.handler`): 1 for the p-token build, 0 for none. -/
def handlerOf (image : ByteArray) : UInt64 :=
  if image.size == pTokenSize && Sha256.hash image == pTokenHash then 1 else 0

/-- Parses and relocates a deployed program (`parseWith`), and notes which native handler it has. -/
def parse (image : ByteArray) : Program := { parseWith image none with handler := handlerOf image }

/-- A point of Curve25519 from its 32 bytes, written the Edwards way (0) or the Ristretto way (1); and back. -/
def curvePoint (written : UInt64) (b : ByteArray) : Option Ed25519.Point :=
  if written == 0 then Ed25519.Point.decode b else Ed25519.Ristretto.decode b

def curveBytes (written : UInt64) (p : Ed25519.Point) : ByteArray :=
  if written == 0 then Ed25519.Point.encode p else Ed25519.Ristretto.encode p

def settled : Nat := 0xFFFFFFFF

/-- Whether `translated` can give `p` machine code: on a processor that has what the translation uses, for the
versions whose instructions it knows (0, 2 and 3), never under the official Lean toolchain. -/
def Program.translatable (p : Program) : Bool :=
  !(!Fast.compiled || !Fast.anyShift || p.error != "" || !p.tidy || (p.version != 0 && p.version != 2 && p.version != 3)
      || p.count == 0 || p.count > 0x1000000 || (p.version != 2 && !(Jit.frameSafe p.code)))

/-- Gives a program a stretch of addresses for its machine code (`Solana.Jit`), with the way in written
and nothing translated yet: its parts are translated as they first run. Only on a processor that has what
the translation uses, for the versions whose instructions it knows (0, 2 and 3), and never under the
official Lean toolchain, where `Fast.codeReserve` declines. The program is otherwise unchanged, and
means the same either way. -/
def Program.translated (p : Program) : Program :=
  if !p.translatable then
    { p with uses := settled }
  else
    let base := Fast.codeReserve (Jit.sizeOf p.count)
    let head := Jit.withSpares (Jit.entry p.count p.roRegion).1
    if base == 0 || head.size > Jit.tableAt || Fast.codeWrite base head == 0 then { p with uses := settled }
    else { p with native := base + Jit.entryAt.toUInt64, starts := Jit.starts p.code p.syscalls p.calls p.count p.version.toUInt64 }

/-- Translates the run of `p` that begins at instruction `pc` (`Jit.trace`), adds it to the program's
machine code, notes in its table where it is, points every jump that waited for it there, and notes the
jumps of its own that wait. False if it does not fit or could not be written. -/
def Program.extend (p : Program) (pc : Nat) : Bool := Id.run do
  let base := p.native - Jit.entryAt.toUInt64
  let (_, dispatch, leave) := Jit.entry p.count p.roRegion
  let fill := Fast.codeRead base
  let coldFill := Fast.codeRead (base + 8)
  let (run, cold, waiting) := Jit.trace p.code p.syscalls p.calls p.starts p.count pc p.version.toUInt64 p.textAddr base
    fill.toNat coldFill.toNat dispatch leave
  let next := (fill + run.size.toUInt64 + 15) / 16 * 16
  let coldNext := coldFill + cold.size.toUInt64
  let pending := (Jit.pendingAt p.count).toUInt64
  let mut ok := next <= (Jit.coldOf p.count).toUInt64 && coldNext <= (Jit.sizeOf p.count).toUInt64
    && Fast.codeWrite (base + fill) run != 0 && Fast.codeWrite (base + coldFill) cold != 0
    && Fast.codeWrite (base + Jit.tableAt.toUInt64 + 4 * pc.toUInt64) (Fast.push32 ByteArray.empty (fill - Jit.tableAt.toUInt64)) != 0
    && Fast.codeWrite base (Fast.push64 (Fast.push64 ByteArray.empty next) coldNext) != 0
  -- the jumps that waited for this run, newest first
  let mut stub := if ok then Fast.codeRead (base + pending + 4 * pc.toUInt64) &&& 0xFFFFFFFF else 0
  let mut left := p.count
  while ok && stub != 0 && left != 0 do
    let note := Fast.codeRead (base + stub + Jit.stubNote.toUInt64)
    let site := note &&& 0xFFFFFFFF
    ok := Fast.codeWrite (base + site) (Fast.push32 ByteArray.empty (fill - (site + 4))) != 0
    stub := note >>> 32
    left := left - 1
  ok := ok && Fast.codeWrite (base + pending + 4 * pc.toUInt64) (Fast.push32 ByteArray.empty 0) != 0
  -- and those of its own that wait
  for hw : w in [0:waiting.size / 2] do
    have : w < waiting.size / 2 := hw.upper
    let target := waiting[2 * w]'(by omega)
    let at_ := waiting[2 * w + 1]'(by omega)
    ok := ok && Fast.codeWrite (base + pending + 4 * target) (Fast.push32 ByteArray.empty at_) != 0
  return ok

/-- A step of the hashes `shareKeys` makes. -/
@[inline] def shareMix (h w : UInt64) : UInt64 :=
  let x := (h ^^^ w) * 0x9E3779B97F4A7C15
  x ^^^ (x >>> 29)

/-- The two words by which processes find `p`'s shared machine code (`translatedAs`): of its version (`id`, the
address it is registered at, with `since` and `holderSize`: one version has one code, as the loader will not
change a program in the slot it was deployed in), never 0; and of what is translated (its file's size, where
its code is and how much, its entry, version and constants' region, and 64 words spread over its file). -/
def Program.shareKeys (p : Program) (id : ByteArray) : UInt64 × UInt64 := Id.run do
  let mut h : UInt64 := 0x51A3ED
  for i in [0:id.size / 8] do
    h := shareMix h (Wire.u64 id (8 * i))
  h := shareMix (shareMix (shareMix h id.size.toUInt64) p.since) p.holderSize.toUInt64
  let mut c : UInt64 := 0xC0DE
  for v in #[p.elf.size.toUInt64, p.textOff.toUInt64, p.count.toUInt64, p.entry.toUInt64, p.version.toUInt64, p.roRegion, p.textAddr] do
    c := shareMix c v
  let n := (p.elf.size / 8).toUInt64
  if n != 0 then
    for k in [0:64] do
      c := shareMix c (Wire.u64 p.elf (8 * (k.toUInt64 * n / 64)).toNat)
  return (if h == 0 then 1 else h, c)

/-- `translated`, sharing the machine code with the processes forked after `Fast.codeShare` made a directory
for it (`replay --shared-code`), if it did: the first of them to need a version's code (`shareKeys`) makes
its stretch, marked shared (`Jit.sharedAt`), and notes it in the directory; the others find it there, and
add to it as its parts first run in each (`extendShared`). A program whose entry is being made by another,
or was left half made (by one that stopped), or that finds the directory full or the shared code at
`Jit.sharedMostOf`, has a stretch of its own, as without a directory. The directory's first entry counts the
bytes of shared code made, then says how many may be (0: `Jit.sharedMost`); each other is a version's: its two
keys, then its stretch (0 until made). -/
def Program.translatedAs (p : Program) (id : ByteArray) : Program := Id.run do
  let dir := Fast.codeShared p.count.toUInt64
  if dir == 0 || !p.translatable then
    return p.translated
  let (h1, h2) := p.shareKeys id
  -- (made before an entry is taken, so that one is half made for as short a time as can be)
  let head := Jit.withSpares (Jit.entry p.count p.roRegion).1
  if head.size > Jit.sharedAt then
    return p.translated
  let mut i := h1 % (Jit.sharedEntries - 1) + 1
  for _ in [0:64] do
    let e := dir + 64 * i
    let w := Fast.codeRead e
    if w == h1 then
      -- (one being made is waited for, a while: its maker has only to write the code's start; past that,
      -- it is taken to have stopped)
      let mut w2 := Fast.codeRead (e + 8)
      let mut base := Fast.codeRead (e + 16)
      let mut looks : Nat := 0
      while (w2 == 0 || (w2 == h2 && base == 0)) && looks < Jit.sharedLooks do
        w2 := Fast.codeRead (e + 8)
        base := Fast.codeRead (e + 16)
        looks := looks + 1
      if w2 == h2 then
        if base == 0 then
          return p.translated
        return { p with native := base + Jit.entryAt.toUInt64, starts := Jit.starts p.code p.syscalls p.calls p.count p.version.toUInt64 }
      if w2 == 0 then
        return p.translated
      i := i % (Jit.sharedEntries - 1) + 1
    else if w == 0 then
      if Fast.codeRead dir >= Jit.sharedMostOf dir then
        return p.translated
      -- (taken by another meanwhile: looked at again)
      if Fast.codeSwap e 0 h1 == 0 then
        let base := Fast.codeReserve (Jit.sizeOf p.count)
        if base == 0 || Fast.codeWrite base head == 0
            || Fast.codeWrite (base + Jit.sharedAt.toUInt64) (Fast.push64 ByteArray.empty 1) == 0 then
          return { p with uses := settled }
        if Fast.codeSwap (e + 8) 0 h2 != 0 || Fast.codeSwap (e + 16) 0 base != 0 then
          return { p with uses := settled }
        return { p with native := base + Jit.entryAt.toUInt64, starts := Jit.starts p.code p.syscalls p.calls p.count p.version.toUInt64 }
    else
      i := i % (Jit.sharedEntries - 1) + 1
  return p.translated

/-- `extend` for a stretch processes share (`translatedAs`), which any of them may be running and adding to
at once: nothing in it is ever changed, only added to. The run's place, and its rarely run code's, are taken
from what is handed out (`Fast.codeSwap` on the stretch's first two words: when another took them first, the
run is traced again where they now end); then it is written there, where no code has run; and only then is
its place noted in the table (`Fast.codeSwap`), which is what makes it found: by the dispatch, and by runs
traced after. If another process noted the run first, this one's copy is left unused. A jump waiting for a
run is never pointed at it: its stub goes through the table each time, and finds it there. True if the run
is in the table (this process's or another's), false if it does not fit. -/
def Program.extendShared (p : Program) (pc : Nat) : Bool := Id.run do
  let base := p.native - Jit.entryAt.toUInt64
  let slot := base + Jit.tableAt.toUInt64 + 4 * pc.toUInt64
  let word := slot &&& 0xFFFFFFFFFFFFFFF8
  let shift := (slot &&& 4) * 8
  if (Fast.codeRead word >>> shift) &&& 0xFFFFFFFF != 0 then
    return true
  let (_, dispatch, leave) := Jit.entry p.count p.roRegion
  let hotEnd := (Jit.coldOf p.count).toUInt64
  let coldEnd := (Jit.sizeOf p.count).toUInt64
  let mut fill := Fast.codeRead base
  let mut coldFill := Fast.codeRead (base + 8)
  -- 0: the run's place not taken yet; 1: taken, its rarely run code's not; 2: both
  let mut stage : Nat := 0
  let mut hotSize : Nat := 0
  let mut run := ByteArray.empty
  let mut cold := ByteArray.empty
  for _ in [0:64] do
    if stage < 2 then
      let (r, c, _) := Jit.trace p.code p.syscalls p.calls p.starts p.count pc p.version.toUInt64 p.textAddr base
        fill.toNat coldFill.toNat dispatch leave
      if stage == 0 then
        let next := (fill + r.size.toUInt64 + 15) / 16 * 16
        if next > hotEnd then
          return false
        let was := Fast.codeSwap base fill next
        if was == fill then
          stage := 1
          hotSize := r.size
        else
          fill := was
      if stage == 1 then
        let coldNext := coldFill + c.size.toUInt64
        if r.size != hotSize || coldNext > coldEnd then
          return false
        let was := Fast.codeSwap (base + 8) coldFill coldNext
        if was == coldFill then
          stage := 2
          run := r
          cold := c
        else
          coldFill := was
  if stage != 2 || Fast.codeWrite (base + fill) run == 0 || Fast.codeWrite (base + coldFill) cold == 0 then
    return false
  -- found from here on: its place in the table (four bytes of an aligned eight, the other four perhaps another run's)
  let at_ := fill - Jit.tableAt.toUInt64
  for _ in [0:64] do
    let old := Fast.codeRead word
    if (old >>> shift) &&& 0xFFFFFFFF != 0 then
      return true
    if Fast.codeSwap word old (old ||| (at_ <<< shift)) == old then
      -- (the bytes of shared code made, for `Jit.sharedMost`)
      let dir := Fast.codeShared base
      let mut total := if dir == 0 then 0 else Fast.codeRead dir
      let mut added := dir == 0
      for _ in [0:64] do
        if !added then
          let was := Fast.codeSwap dir total (total + run.size.toUInt64 + cold.size.toUInt64)
          if was == total then
            added := true
          else
            total := was
      return added || total != 0xFFFFFFFFFFFFFFFF
  return false

/-- `extend`, or `extendShared` for a stretch processes share. -/
def Program.extendAny (p : Program) (pc : Nat) : Bool :=
  if Fast.codeRead (p.native - Jit.entryAt.toUInt64 + Jit.sharedAt.toUInt64) != 0 then p.extendShared pc else p.extend pc

/-- `used`, for the program registered at `id`: the first time, its stretch for machine code is the one
processes share, if they do (`translatedAs`). -/
def Program.usedAs (p : Program) (id : ByteArray) : Program :=
  if p.uses == settled then p
  else if p.native == 0 then p.translatedAs id
  else { p with uses := if p.uses < 0xFFFFFFF0 then p.uses + 1 else p.uses }

/-- Notes that a program has run once more; the first time, gives it its stretch for machine code. -/
def Program.used (p : Program) : Program :=
  if p.uses == settled then p
  else if p.native == 0 then p.translated
  else { p with uses := if p.uses < 0xFFFFFFF0 then p.uses + 1 else p.uses }

/-- Loads a program as the runtime loads a deployed one: parses it, refuses it if the verifier does
(`Program.verified`, as `Bank.withPrograms` does), and makes it ready to be translated as it runs, if this
machine can run the translation. -/
def load (image : ByteArray) : Program := (parse image).verified.translated

/-- `load` without the verifier, for tests that run arbitrary instructions on purpose (the machine code
against the interpreter on random programs). Nothing the client runs loads a program this way. -/
def loadUnverified (image : ByteArray) : Program := (parse image).translated

-- ------------------------------------------------------------------- memory
--
-- Writable memory is one array: the stack, then the heap, then the input
-- region. `locate` turns a virtual address range into an index into that
-- array, or into the program file (marked by `progBase`) for read-only data.

def progBase : Nat := 0x10000000000

/-- The input region: how long it is, and where in it each account's data lies. After an account's data
comes room for it to grow (10,240 bytes), which is not there until used: reading it is an error, and
writing it, for an account the program may change, brings all of it into being. An account the program
may not change cannot be written at all. And an access must lie in one stretch: one account's data, or
the bytes between two. (How validators map accounts into a program's memory since epoch 1097.) -/
structure Input where
  len : Nat
  /-- four words an account, in address order: where its data starts, how much of it is there, how much
  room it has, and why the program may not change it (0: it may, 1: not passed as writable, 2: another's) -/
  zones : Array UInt64
  deriving Inhabited

namespace Input

/-- The last account whose data starts at or before `off`; the number of accounts if there is none. -/
def before (i : Input) (off : Nat) : Nat := Id.run do
  let count := i.zones.size / 4
  let mut low := 0
  let mut high := count
  while low < high do
    let mid := (low + high) / 2
    -- (`mid < count` always holds: written out, it shows that `4 * mid` and `mid + 1` stay small)
    if (if h : mid < count then (i.zones[4 * mid]'(by omega)).toNat <= off else false) then
      low := mid + 1
    else
      high := mid
  return if low == 0 then count else low - 1

-- (Below, sums of offsets are taken as words: none comes near 2^64.)

/-- May `len` bytes at offset `off` be read (or written)? -/
def allows (i : Input) (off len : Nat) (write : Bool) : Bool :=
  let count := i.zones.size / 4
  let stop := (off + len).toUInt64
  if off + len > i.len then false
  else if h0 : i.zones.size < 4 then true
  else
    let k := i.before off
    if h : k < count then
      let start := i.zones[4 * k]'(by omega)
      if off.toUInt64 < start + i.zones[4 * k + 2]'(by omega) then
        stop <= start + i.zones[4 * k + 1]'(by omega) && !(write && i.zones[4 * k + 3]'(by omega) != 0)
      else stop <= (if h1 : k + 1 < count then i.zones[4 * k + 4]'(by omega) else i.len.toUInt64)
    else stop <= i.zones[0]'(by omega)

/-- Before a write of `len` bytes at `off`: an account the program may change gets all its room, if the write reaches into it. -/
def grown (i : Input) (off len : Nat) : Input := Id.run do
  let mut zones : Vector UInt64 i.zones.size := ⟨i.zones, rfl⟩
  for hk : k in [0:i.zones.size / 4] do
    have : k < i.zones.size / 4 := hk.upper
    let start := zones[4 * k]'(by omega)
    if zones[4 * k + 3]'(by omega) == 0 && off.toUInt64 < start + zones[4 * k + 2]'(by omega) && (off + len).toUInt64 > start + zones[4 * k + 1]'(by omega) then
      zones := zones.set (4 * k + 1) (if zones[4 * k + 2]'(by omega) < 10485760 then zones[4 * k + 2]'(by omega) else 10485760) (by omega)
  return ⟨i.len, zones.toArray⟩

/-- After a call to another program: the account whose data starts at `start` has `size` bytes of it,
and may or may not be changed (`may` as in `zones`: the call can have given it another owner). -/
def resized (i : Input) (start size : Nat) (may : UInt64) : Input :=
  let k := i.before start
  if h : k < i.zones.size / 4 then
    if (i.zones[4 * k]'(by omega)).toNat == start then
      ⟨i.len, (i.zones.set (4 * k + 1) size.toUInt64 (by omega)).set (4 * k + 3) may (by simp only [Array.size_set]; omega)⟩
    else i
  else i

/-- How much of the data starting at `start` is there (0 if no account's data starts there). -/
def present (i : Input) (start : Nat) : Nat :=
  let k := i.before start
  if h : k < i.zones.size / 4 then (if (i.zones[4 * k]'(by omega)).toNat == start then (i.zones[4 * k + 1]'(by omega)).toNat else 0) else 0

/-- The stretch that holds offset `off`: where it starts, how long it is, and whether it may be written. -/
def stretch (i : Input) (off : Nat) : Nat × Nat × Bool :=
  let count := i.zones.size / 4
  if h0 : i.zones.size < 4 then (0, i.len, true)
  else
    let k := i.before off
    if h : k < count then
      let start := i.zones[4 * k]'(by omega)
      let room := start + i.zones[4 * k + 2]'(by omega)
      if off.toUInt64 < room then (start.toNat, (i.zones[4 * k + 1]'(by omega)).toNat, i.zones[4 * k + 3]'(by omega) == 0)
      else (room.toNat, (if h1 : k + 1 < count then (i.zones[4 * k + 4]'(by omega)).toNat else i.len) - room.toNat, true)
    else (0, (i.zones[0]'(by omega)).toNat, true)

/-- Why an access inside an account's space was refused: 1 or 2 as in `zones` (a write to what may not
be changed), 5 for a read past the data of such an account (the program expected more data than there
is), 20 for reaching past the data of one it may change; 0 if the access is not in an account's space. -/
def why (i : Input) (off len : Nat) (write : Bool) : UInt64 :=
  let count := i.zones.size / 4
  let k := i.before off
  if h : k < count then
    let room := (i.zones[4 * k]'(by omega) + i.zones[4 * k + 2]'(by omega)).toNat
    let may := i.zones[4 * k + 3]'(by omega)
    if off >= room || len > room - off then 0
    else if write && may != 0 then may
    else if may != 0 then 5
    else 20
  else 0

/-- The input without its accounts marked: for the runtime's own reads and writes of account data. -/
def plain (i : Input) : Input := ⟨i.len, Array.emptyWithCapacity 0⟩

end Input

def locate (p : Program) (input : Input) (addr : UInt64) (len : Nat) (write : Bool) : Nat :=
  let region := addr >>> 32
  let off := (addr &&& 0xFFFFFFFF).toNat
  if len > 0x10000000 then Wire.bad
  else if region == 2 then (if off + len <= stackBytes then off else Wire.bad)
  else if region == 3 then (if off + len <= p.heap then stackBytes + off else Wire.bad)
  else if region == 4 then (if input.allows off len write then stackBytes + p.heap + off else Wire.bad)
  else if region == p.roRegion && !write then
    (if off >= p.roLow && off + len <= p.roHigh then progBase + (off - p.roLow + p.roFile) else Wire.bad)
  else Wire.bad

def loadAt (p : Program) (mem : ByteArray) (idx size : Nat) : UInt64 :=
  if idx >= progBase then
    let o := idx - progBase
    if size == 1 then Wire.u8 p.elf o else if size == 2 then Wire.u16 p.elf o
    else if size == 4 then Wire.u32 p.elf o else Wire.u64 p.elf o
  else if size == 1 then Wire.u8 mem idx else if size == 2 then Wire.u16 mem idx
  else if size == 4 then Wire.u32 mem idx else Wire.u64 mem idx

/-- The bytes at `[addr, addr + len)`, wherever they live; `none` if any are unmapped. -/
def readBytes (p : Program) (mem : ByteArray) (input : Input) (addr len : UInt64) : Option ByteArray :=
  if len > 0x10000000 then none
  else if len == 0 then some ByteArray.empty   -- nothing is read, so any address will do (Rust's empty slices point nowhere)
  else
    let idx := locate p input addr len.toNat false
    if !(Wire.ok idx) then none
    else if idx >= progBase then
      let o := min (idx - progBase) p.elf.size   -- (past the end of the file there is nothing either way)
      some (p.elf.extract o (o + len.toNat))
    else some (mem.extract idx (idx + len.toNat))

/-- Whether the bytes at `addr` can be read and are exactly `expected`, without copying them out. -/
def holds (p : Program) (mem : ByteArray) (input : Input) (addr : UInt64) (expected : ByteArray) : Bool :=
  if expected.size == 0 then true
  else
    let idx := locate p input addr expected.size false
    if !(Wire.ok idx) then false
    else if idx >= progBase then Fast.sameAt p.elf (idx - progBase) expected 0 expected.size
    else Fast.sameAt mem idx expected 0 expected.size

/-- Where `len` writable bytes at `addr` live, or `Wire.bad`. Lengths beyond any region are refused first. -/
def writable (p : Program) (input : Input) (addr len : UInt64) : Nat :=
  if len > 0x10000000 then Wire.bad
  else if len == 0 then 0   -- nothing is written, so any address will do
  else locate p input addr len.toNat true

/-- The input before a system call writes `len` bytes at `addr`: if the write reaches into the room
after the data of an account the program may change, that room comes into being. (Done for the calls
that copy and fill memory; any other call writing there is refused, which validators would not do.) -/
def grownFor (input : Input) (addr len : UInt64) : Input :=
  if addr >>> 32 != 4 || len == 0 || len > 0x10000000 || input.allows (addr &&& 0xFFFFFFFF).toNat len.toNat true then input
  else input.grown (addr &&& 0xFFFFFFFF).toNat len.toNat

-- --------------------------------------------------------------- arithmetic

/-- Signed "less than" on two's-complement words. -/
@[inline] def slt (a b : UInt64) : Bool := (a ^^^ 0x8000000000000000) < (b ^^^ 0x8000000000000000)

/-- Arithmetic shift right by `n` (0..63). -/
def arsh (a n : UInt64) : UInt64 :=
  if n == 0 then a
  else if a &&& 0x8000000000000000 != 0 then (a >>> n) ||| (0xFFFFFFFFFFFFFFFF <<< (64 - n))
  else a >>> n

def bswap (x : UInt64) (bytes : Nat) : UInt64 := Id.run do
  let mut r : UInt64 := 0
  for i in [0:bytes] do
    r := (r <<< 8) ||| ((x >>> (8 * i).toUInt64) &&& 0xFF)
  return r

/-- The 64-bit operations. `op` is the high nibble of the opcode. Division by zero is the caller's problem. -/
def alu64 (op a b : UInt64) : UInt64 :=
  if op == 0x00 then a + b
  else if op == 0x10 then a - b
  else if op == 0x20 then a * b
  else if op == 0x30 then a / b
  else if op == 0x40 then a ||| b
  else if op == 0x50 then a &&& b
  else if op == 0x60 then a <<< (b &&& 63)
  else if op == 0x70 then a >>> (b &&& 63)
  else if op == 0x80 then 0 - a
  else if op == 0x90 then a % b
  else if op == 0xa0 then a ^^^ b
  else if op == 0xb0 then b
  else arsh a (b &&& 63)

/-- The 32-bit operations of sBPF v0. Add, subtract and multiply sign-extend
their 32-bit result to 64 bits; everything else zero-extends. -/
def alu32 (op a b : UInt64) : UInt64 :=
  let x := a &&& 0xFFFFFFFF
  let y := b &&& 0xFFFFFFFF
  if op == 0x00 then sext32 ((x + y) &&& 0xFFFFFFFF)
  else if op == 0x10 then sext32 ((x - y) &&& 0xFFFFFFFF)
  else if op == 0x20 then sext32 ((x * y) &&& 0xFFFFFFFF)
  else if op == 0x30 then x / y
  else if op == 0x40 then x ||| y
  else if op == 0x50 then x &&& y
  else if op == 0x60 then (x <<< (y &&& 31)) &&& 0xFFFFFFFF
  else if op == 0x70 then x >>> (y &&& 31)
  else if op == 0x80 then (0 - x) &&& 0xFFFFFFFF
  else if op == 0x90 then x % y
  else if op == 0xa0 then x ^^^ y
  else if op == 0xb0 then y
  else arsh (sext32 x) (y &&& 31) &&& 0xFFFFFFFF

/-- The high 64 bits of the unsigned 128-bit product. -/
def umulh (a b : UInt64) : UInt64 :=
  let al := a &&& 0xFFFFFFFF
  let ah := a >>> 32
  let bl := b &&& 0xFFFFFFFF
  let bh := b >>> 32
  let mid := ((al * bl) >>> 32) + ((al * bh) &&& 0xFFFFFFFF) + ((ah * bl) &&& 0xFFFFFFFF)
  ah * bh + ((al * bh) >>> 32) + ((ah * bl) >>> 32) + (mid >>> 32)

def negative (a : UInt64) : Bool := a &&& 0x8000000000000000 != 0

/-- The high 64 bits of the signed 128-bit product. -/
def smulh (a b : UInt64) : UInt64 :=
  umulh a b - (if negative a then b else 0) - (if negative b then a else 0)

/-- Signed division and remainder, rounding toward zero. The caller rules out zero and overflow. -/
def sdiv (a b : UInt64) : UInt64 :=
  let q := (if negative a then 0 - a else a) / (if negative b then 0 - b else b)
  if negative a != negative b then 0 - q else q

def srem (a b : UInt64) : UInt64 :=
  let r := (if negative a then 0 - a else a) % (if negative b then 0 - b else b)
  if negative a then 0 - r else r

/-- Whether a conditional jump is taken. `op` is the high nibble of the opcode. -/
def jumpTaken (op a b : UInt64) : Bool :=
  if op == 0x10 then a == b
  else if op == 0x20 then a > b
  else if op == 0x30 then a >= b
  else if op == 0x40 then a &&& b != 0
  else if op == 0x50 then a != b
  else if op == 0x60 then slt b a
  else if op == 0x70 then !(slt a b)
  else if op == 0xa0 then a < b
  else if op == 0xb0 then a <= b
  else if op == 0xc0 then slt a b
  else !(slt b a)

-- ----------------------------------------------------------------- accounts

/-- An account: an address, the program that owns it, a balance and data. -/
structure Account where
  key : ByteArray
  owner : ByteArray
  lamports : UInt64
  data : ByteArray
  executable : Bool
  deriving Inhabited

/-- Account `i`, or an empty one if there is none (the runtime makes sure every reference names one). -/
def accountOf (accounts : Array Account) (i : Nat) : Account :=
  if h : i < accounts.size then accounts[i]'h else ⟨ByteArray.empty, ByteArray.empty, 0, ByteArray.empty, false⟩

def notFound : Nat := 0xFFFFFFFF

-- ----------------------------------------------------- finding things by address
--
-- A table of slots, a power of two of them, each holding 0 or a position + 1 in some array of addresses.
-- An address starts looking at the slot its bytes name and walks on until it finds itself or an empty
-- slot. (The bytes are taken from the middle: chosen addresses share their beginnings or their ends.)

def slotOf (key : ByteArray) (size : Nat) : UInt64 :=
  ((Wire.u64 key 8 ^^^ (Wire.u64 key 16 * 0x9E3779B97F4A7C15)) >>> 20) % size.toUInt64

/-- The position of `key` among `keys`, by way of the table; `notFound` if it is not there. -/
def keyAt (slots : Array UInt64) (keys : Array ByteArray) (key : ByteArray) : Nat := Id.run do
  let first := slotOf key slots.size
  for hi : i in [0:slots.size] do
    let s := (slots[(first + i.toUInt64).toNat % slots.size]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi.upper))).toNat
    if s == 0 then
      return notFound
    if (if h : s - 1 < keys.size then keys[s - 1]'h == key else false) then
      return s - 1
  return notFound

/-- The table, with `key` now naming `position` (replacing what it named before, if anything). The array
of addresses is the one `position` refers to, with `key` in it or not yet. -/
def keyLink (slots : Array UInt64) (keys : Array ByteArray) (key : ByteArray) (position : Nat) : Array UInt64 := Id.run do
  let first := slotOf key slots.size
  for hi : i in [0:slots.size] do
    let at_ := (first + i.toUInt64).toNat % slots.size
    have : at_ < slots.size := Nat.mod_lt _ (Nat.zero_lt_of_lt hi.upper)
    let s := slots[at_].toNat
    if s == 0 || (if h : s - 1 < keys.size then keys[s - 1]'h == key else false) then
      return slots.set at_ (position.toUInt64 + 1)
  return slots

/-- The same for accounts, by their addresses. -/
def accountAt (slots : Array UInt64) (accounts : Array Account) (key : ByteArray) : Nat := Id.run do
  let first := slotOf key slots.size
  for hi : i in [0:slots.size] do
    let s := (slots[(first + i.toUInt64).toNat % slots.size]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi.upper))).toNat
    if s == 0 then
      return notFound
    if (if h : s - 1 < accounts.size then (accounts[s - 1]'h).key == key else false) then
      return s - 1
  return notFound

def accountLink (slots : Array UInt64) (accounts : Array Account) (key : ByteArray) (position : Nat) : Array UInt64 := Id.run do
  let first := slotOf key slots.size
  for hi : i in [0:slots.size] do
    let at_ := (first + i.toUInt64).toNat % slots.size
    have : at_ < slots.size := Nat.mod_lt _ (Nat.zero_lt_of_lt hi.upper)
    let s := slots[at_].toNat
    if s == 0 || (if h : s - 1 < accounts.size then (accounts[s - 1]'h).key == key else false) then
      return slots.set at_ (position.toUInt64 + 1)
  return slots

/-- `accountLink` for the account about to be pushed (at `accounts.size`), the table first doubled, and every
account linked again, when the accounts would fill half of it: a link then always finds room, however many
accounts there are. (`accountLink` on a full table links nothing, and the account is then not found.)
`slots` is read before it is taken: a parameter read after `t := slots` keeps a second reference to the
table until the function returns, and the link then copied all of it (half a megabyte, for a block's first
65,536 slots) for every account a block changes. -/
def accountLinkGrowing (slots : Array UInt64) (accounts : Array Account) (key : ByteArray) : Array UInt64 := Id.run do
  let size := slots.size
  let mut t := slots
  if 2 * (accounts.size + 1) > size then
    t := Array.replicate (2 * size + 1024) 0
    for h : k in [0:accounts.size] do
      t := accountLink t accounts (accounts[k]'h.upper).key k
  return accountLink t accounts key accounts.size

/-- A reference to an account by an instruction: which one, and with what rights. -/
structure Meta where
  index : Nat
  signer : Bool
  writable : Bool
  deriving Inhabited

/-- The `Clock` sysvar a program can ask for. -/
structure Clock where
  slot : UInt64
  epochStartTimestamp : UInt64
  epoch : UInt64
  leaderScheduleEpoch : UInt64
  unixTimestamp : UInt64
  deriving Inhabited

/-- The other sysvars: cluster state a program can ask about, each in its
serialized form, exactly as its sysvar account stores it. -/
structure Sysvars where
  /-- lamports per byte (u64), exemption threshold (f64), burn percentage (u8) -/
  rent : ByteArray
  /-- slots per epoch, leader schedule offset, warmup flag, first normal epoch and slot -/
  epochSchedule : ByteArray
  /-- the state of the current epoch's reward distribution (81 bytes) -/
  epochRewards : ByteArray
  /-- a vector of (slot, hash) for recent slots, newest first -/
  slotHashes : ByteArray
  /-- a vector of (epoch, effective, activating, deactivating) stake -/
  stakeHistory : ByteArray
  lastRestartSlot : UInt64
  /-- sysvars there are none of (`sysvarBit`): never on a chain, which has them all, but a program can be run
  where some are not given (the shared conformance fixtures), and then asking for one fails -/
  missing : UInt64
  deriving Inhabited

/-- One instruction that has been processed, or is being processed: how deep
in the chain of calls it ran (1 = named by the transaction), and what it was. -/
structure Frame where
  depth : Nat
  program : ByteArray
  metas : Array Meta
  data : ByteArray
  /-- the units it took, the programs it called included (set as it returns) -/
  units : UInt64
  /-- for a program with a native handler (`Machine.tokenNative` on): how it ran (`Solana.TokenNative`: 1 natively,
  2 both ways and the same, 3 as sBPF because the native path declined, with the reason at bit 8); else 0 -/
  how : UInt64
  deriving Inhabited

/-- The programs that exist, and the world they run in. -/
structure Machine where
  ids : Array ByteArray
  programs : Array Program
  clock : Clock
  budget : UInt64
  sysvars : Sysvars
  /-- bytes of heap each program gets -/
  heap : Nat
  /-- the latest blockhash (32 bytes), or empty if there is none -/
  blockhash : ByteArray
  lamportsPerSignature : UInt64
  /-- for looking into a transaction: stop it after this many compute units, whatever it asked for (0 = no cap) -/
  cap : UInt64
  /-- where each address in `ids` is (see `keyAt`); the latest registration of an address is the one found -/
  index : Array UInt64
  /-- run every program with the interpreter, even one that has been translated into machine code -/
  interpret : Bool
  /-- the stake active in the current epoch: the total, then each validator's vote account and its stake (40 bytes) -/
  stakes : ByteArray
  /-- the features on that are not on everywhere (`Solana.Features`: bit i for the i-th of `Features.ids`) -/
  features : UInt64
  /-- features mainnet has on, run as if they were off (`Features.withheldCollector`): never when following a
  chain; for running a program as the shared conformance fixtures, made without them, do -/
  withheld : UInt64
  /-- keep the input region a program leaves (`State.image`): for comparing a program with its source -/
  keepImage : Bool
  /-- run the programs that have a native handler (`Program.handler`) natively where it covers the instruction:
  0 never, 1 natively, 2 both ways, stopping the instruction if they differ (`Solana.TokenNative`) -/
  tokenNative : UInt64
  deriving Inhabited

/-- Everything an instruction can change. `status` is `finished` (0) while
all is well; `r0` carries a failing program's error code. `trace` lists
every instruction processed so far in the transaction, calls included. -/
structure State where
  accounts : Array Account
  units : UInt64
  logs : Array String
  returnData : ByteArray
  status : UInt64
  r0 : UInt64
  detail : String
  trace : Array Frame
  /-- with `Machine.keepImage`: the input region of the last program run, as it left it (else empty) -/
  image : ByteArray
  deriving Inhabited

/-- `st` with frame `i` given the units taken since `before`. -/
def State.spent (st : State) (i : Nat) (before : UInt64) : State :=
  let ⟨accounts, units, logs, returnData, status, r0, detail, trace, image⟩ := st
  ⟨accounts, units, logs, returnData, status, r0, detail,
    if h : i < trace.size then trace.set i { trace[i] with units := units - before } h else trace, image⟩

@[inline] def zeros (b : ByteArray) (n : Nat) : ByteArray := Fast.pushZeros b n

/-- The system program's address: 32 zero bytes. -/
def systemProgram : ByteArray := zeros ByteArray.empty 32

def loaderId : ByteArray := Base58.decode "BPFLoaderUpgradeab1e11111111111111111111111"
def loaderV2 : ByteArray := Base58.decode "BPFLoader2111111111111111111111111111111111"
def loaderV1 : ByteArray := Base58.decode "BPFLoader1111111111111111111111111111111111"
def nativeLoader : ByteArray := Base58.decode "NativeLoader1111111111111111111111111111111"
def ed25519Program : ByteArray := Base58.decode "Ed25519SigVerify111111111111111111111111111"
def secp256k1Program : ByteArray := Base58.decode "KeccakSecp256k11111111111111111111111111111"
def secp256r1Program : ByteArray := Base58.decode "Secp256r1SigVerify1111111111111111111111111"

/-- Whether a program may call `callee` with `data` (Agave's `check_authorized_program`). Not the
loaders, save for the upgradeable loader's Upgrade (3), SetAuthority (4), Close (5) and
SetAuthorityChecked (7); not the signature-checking precompiles. -/
def mayInvoke (callee data : ByteArray) : Bool :=
  if callee == nativeLoader || callee == loaderV2 || callee == loaderV1 then false
  else if callee == loaderId then
    let kind := Wire.u8 data 0
    data.size > 0 && (kind == 3 || kind == 4 || kind == 5 || kind == 7)
  else !(callee == ed25519Program || callee == secp256k1Program || callee == secp256r1Program)

def computeBudgetProgram : ByteArray := Base58.decode "ComputeBudget111111111111111111111111111111"
def sysvarOwner : ByteArray := Base58.decode "Sysvar1111111111111111111111111111111111111"
def clockSysvar : ByteArray := Base58.decode "SysvarC1ock11111111111111111111111111111111"
def rentSysvar : ByteArray := Base58.decode "SysvarRent111111111111111111111111111111111"
def epochScheduleSysvar : ByteArray := Base58.decode "SysvarEpochSchedu1e111111111111111111111111"
def epochRewardsSysvar : ByteArray := Base58.decode "SysvarEpochRewards1111111111111111111111111"
def slotHashesSysvar : ByteArray := Base58.decode "SysvarS1otHashes111111111111111111111111111"
def stakeHistorySysvar : ByteArray := Base58.decode "SysvarStakeHistory1111111111111111111111111"
def lastRestartSlotSysvar : ByteArray := Base58.decode "SysvarLastRestartS1ot1111111111111111111111"

/-- The sysvars of a quiet cluster. Rent is what Agave serves today: 6,960
lamports per byte with a threshold of 1.0 (older descriptions give 3,480 per
byte-year and 2.0, the same minimum balance; programs can tell the two apart,
so it matters for compute units). The epoch schedule is Agave's default
(`EpochSchedule::default()`, as its program tests have it): 432,000 slots per
epoch after a warm-up that ends at epoch 14, slot 524,256. It is not mainnet's
(no warm-up), and is not used on a chain: a replay takes the chain's own sysvar
account for every block. -/
def Sysvars.standard : Sysvars :=
  let rent := (Wire.putU64 (Wire.putU64 (ByteArray.emptyWithCapacity 17) 6960) 0x3FF0000000000000).push 50
  let schedule := Wire.putU64 (Wire.putU64 ((Wire.putU64 (Wire.putU64 (ByteArray.emptyWithCapacity 33) 432000) 432000).push 1) 14) 524256
  ⟨rent, schedule, zeros ByteArray.empty 81, zeros ByteArray.empty 8, zeros ByteArray.empty 8, 0, 0⟩

def Machine.create (clock : Clock) (budget : UInt64) : Machine :=
  ⟨Array.emptyWithCapacity 4, Array.emptyWithCapacity 4, clock, budget, Sysvars.standard, 32768, ByteArray.empty, 5000, 0,
    Array.replicate 64 0, false, ByteArray.empty, 0, 0, false, 0⟩

/-- The smallest balance at which an account with `size` bytes of data is
exempt from rent: (128 + size) bytes at the rate in the Rent sysvar. -/
def Machine.rentMinimum (m : Machine) (size : Nat) : UInt64 :=
  -- lamports per byte, times the threshold (a double: 1.0 today, 2.0 in the older form, and in general a
  -- product of doubles cut to an integer, as Agave's `minimum_balance_unchecked`)
  let base := (128 + size).toUInt64 * Wire.u64 m.sysvars.rent 0
  let threshold := Wire.u64 m.sysvars.rent 8
  if threshold == 0x3FF0000000000000 then base
  else if threshold == 0x4000000000000000 then 2 * base
  else Double.toU64 (Double.mul (Double.ofU64 base) threshold)

/-- Registers a program under an address. -/
def Machine.add (m : Machine) (id : ByteArray) (p : Program) : Machine := Id.run do
  let ids := m.ids.push id
  -- the table is kept at most half full
  let mut index := m.index
  if ids.size * 2 > index.size then
    index := Array.replicate (index.size * 4) 0
    for hi : i in [0:ids.size] do
      index := keyLink index ids (ids[i]'(hi.upper)) i
  else
    index := keyLink index ids id (ids.size - 1)
  return { m with ids := ids, programs := m.programs.push p, index := index }

/-- Where the program registered under `id` is in `programs`, or `notFound`. -/
def Machine.find (m : Machine) (id : ByteArray) : Nat := keyAt m.index m.ids id

/-- Keeps the programs' translated machine code within `budget` bytes, by pick-two eviction (as Agave's
program cache does, and as toly suggested): while there is more, of two programs with code, picked at
random, the one that has run less often gives its code back (`Jit.empty`) and starts counting again. It
keeps its stretch of addresses, so every machine that shares the program can still use it: whatever runs
again is translated again. `seed` picks. -/
def Machine.trim (m : Machine) (budget : Nat) (seed : UInt64) : Machine := Id.run do
  let mut held : Array Nat := Array.emptyWithCapacity 256
  let mut total : UInt64 := 0
  for hi : i in [0:m.programs.size] do
    let p := m.programs[i]'hi.upper
    if p.native != 0 then
      let bytes := Jit.held (p.native - Jit.entryAt.toUInt64) p.count
      if bytes != 0 then
        held := held.push i
        total := total + bytes
  let mut programs := m.programs
  let mut r := seed ||| 1
  while total > budget.toUInt64 && held.size >= 2 do
    r := r ^^^ (r <<< 13)
    r := r ^^^ (r >>> 7)
    r := r ^^^ (r <<< 17)
    let one := (r % held.size.toUInt64).toNat
    let two := ((r >>> 32) % held.size.toUInt64).toNat
    if h : one < held.size ∧ two < held.size then
      let a := held[one]'h.1
      let b := held[two]'h.2
      let usesA := if ha : a < programs.size then (programs[a]'ha).uses else 0
      let usesB := if hb : b < programs.size then (programs[b]'hb).uses else 0
      let (victim, at_) := if usesA <= usesB then (a, one) else (b, two)
      if hv : victim < programs.size then
        let p := programs[victim]'hv
        let base := p.native - Jit.entryAt.toUInt64
        let bytes := Jit.held base p.count
        if Jit.empty base p.count then
          total := total - bytes
          programs := programs.set victim { p with uses := 0 } hv
      -- (out of the running either way: the last takes its place)
      let last := if hl : held.size - 1 < held.size then held[held.size - 1]'hl else 0
      held := (if hs : at_ < held.size then held.set at_ last hs else held).pop
  return { m with programs := programs }

/-- The account that stands for a deployed program when it is passed to another program. -/
def programAccount (id : ByteArray) : Account :=
  ⟨id, loaderId, 1141440, zeros ByteArray.empty 36, true⟩

def findAccount (accounts : Array Account) (key : ByteArray) : Nat := Id.run do
  -- (keys that differ nearly always differ in their first eight bytes: one comparison of words)
  let head := Wire.u64 key 0
  for hi : i in [0:accounts.size] do
    let a := accounts[i]'(hi.upper)
    if Wire.u64 a.key 0 == head && a.key == key then
      return i
  return notFound

/-- Rights an instruction holds over account `index`: bit 0 present, bit 1 signer, bit 2 writable. -/
def rights (metas : Array Meta) (index : Nat) : UInt64 := Id.run do
  let mut r : UInt64 := 0
  for mt in metas do
    if mt.index == index then
      r := r ||| 1 ||| (if mt.signer then 2 else 0) ||| (if mt.writable then 4 else 0)
  return r

/-- For each of `metas`, whether an earlier one names the same account (`isRepeat` for all of them at
once, in one pass). -/
def repeats (metas : Array Meta) : Array Bool := Id.run do
  let mut seen : Vector UInt64 4 := Vector.replicate 4 0
  let mut out : Array Bool := Array.emptyWithCapacity metas.size
  for hi : i in [0:metas.size] do
    let k := (metas[i]'hi.upper).index
    if k < 256 then
      let w := (k / 64) % 4
      let bit := (1 : UInt64) <<< (k % 64).toUInt64
      out := out.push (seen[w]'(Nat.mod_lt _ (by decide)) &&& bit != 0)
      seen := seen.set w (seen[w]'(Nat.mod_lt _ (by decide)) ||| bit) (Nat.mod_lt _ (by decide))
    else
      let mut again := false
      for hj : j in [0:i] do
        if hj2 : j < metas.size then
          if metas[j].index == k then
            again := true
      out := out.push again
  return out

/-- True when an earlier reference in `metas` names the same account as reference `i`. -/
def isRepeat (metas : Array Meta) (i : Nat) : Bool := Id.run do
  if h : i < metas.size then
    for hj : j in [0:i] do
      if (metas[j]'(Nat.lt_trans hj.upper h)).index == (metas[i]'h).index then
        return true
  return false

def State.stop (st : State) (status : UInt64) (detail : String) : State :=
  { st with status := status, detail := detail }

def State.charge (st : State) (units : UInt64) : State :=
  { st with units := st.units + units }

def ruleExecutable : String := "an executable account was modified"
def ruleSpend : String := "lamports were taken from an account the program does not own"
def ruleReadOnlyBalance : String := "the balance of an account that was not passed as writable was changed"
def ruleReadOnly : String := "an account that was not passed as writable was modified"
def ruleData : String := "the data of an account the program does not own was modified"
def ruleOwner : String := "the owner of an account was changed by a program that may not reassign it"

/-- Is every byte zero? (An account changes owner only with data that is.) -/
def zeroed (b : ByteArray) : Bool := Fast.zeroRun b 0 b.size == b.size

/-- Why `program` may not turn `old` into the given balance, owner and data,
or `""` if it may. These are the runtime's ownership rules, checked in the
order Agave checks them: balance, then data, then owner. -/
def changeError (program : ByteArray) (mayWrite : Bool) (old : Account) (lamports : UInt64)
    (owner data : ByteArray) : String :=
  let dataChanged := data != old.data
  let ownerChanged := owner != old.owner
  let owns := old.owner == program
  if lamports == old.lamports && !dataChanged && !ownerChanged then ""
  else if old.executable then ruleExecutable
  else if lamports < old.lamports && !owns then ruleSpend
  else if lamports != old.lamports && !mayWrite then ruleReadOnlyBalance
  else if dataChanged && !mayWrite then ruleReadOnly
  else if dataChanged && !owns then ruleData
  else if ownerChanged && (!owns || !mayWrite || !(zeroed data)) then ruleOwner
  else ""

-- ----------------------------------------------- program-derived addresses

/-- A program address is the hash of seeds, the program's address and a
marker, provided the result is *not* a point on the Ed25519 curve, so that no
private key can exist for it. Only the program itself can sign for it. -/
def createProgramAddress (seeds : Array ByteArray) (programId : ByteArray) : Option ByteArray := Id.run do
  if seeds.size > 16 then
    return none
  let mut message := ByteArray.emptyWithCapacity 128
  for seed in seeds do
    if seed.size > 32 then
      return none
    message := message ++ seed
  message := message ++ programId ++ "ProgramDerivedAddress".toUTF8
  let hash := Sha256.hash message
  -- (whether a hash is a point on the curve is worked out once and remembered, where anything can be:
  -- programs derive the same addresses again and again, and this is most of what deriving one costs)
  let known := Fast.remembered hash
  let onCurve := if known != 0 then known == 2 else Fast.remember hash (if Ed25519.Point.isOnCurve hash then 2 else 1) == 2
  if onCurve then
    return none
  return some hash

/-- Tries bump seeds from 255 downwards until one gives a valid program
address. Returns the address and the bump; the address is empty if none works. -/
def findProgramAddress (seeds : Array ByteArray) (programId : ByteArray) : ByteArray × UInt8 := Id.run do
  for i in [0:256] do
    let bump := (255 - i).toUInt8
    match createProgramAddress (seeds.push (ByteArray.empty.push bump)) programId with
    | some address => return (address, bump)
    | none => pure ()
  return (ByteArray.empty, 0)

-- ---------------------------------------------- reading a call's arguments

/-- A slice of slices: `count` (address, length) pairs at `addr`. -/
def readSlices (p : Program) (mem : ByteArray) (input : Input) (addr count : UInt64) : Option (Array ByteArray) := Id.run do
  if count > 64 then
    return none
  let mut out : Array ByteArray := Array.emptyWithCapacity count.toNat
  for i in [0:count.toNat] do
    match readBytes p mem input (addr + 16 * i.toUInt64) 16 with
    | none => return none
    | some pair =>
      match readBytes p mem input (Wire.u64 pair 0) (Wire.u64 pair 8) with
      | none => return none
      | some bytes => out := out.push bytes
  return some out

/-- Whether `addr` is aligned for a value that needs `n`-byte alignment, as Agave checks the pointers a program
passes to a system call (`check_aligned`); programs of the first loader are not checked. -/
def Program.aligned (p : Program) (addr n : UInt64) : Bool := p.packed || addr % n == 0

/-- The seeds a program passes to derive an address, read as Agave reads them
(`translate_and_check_program_address_inputs`): the `count` (address, length) pairs at `addr` must be
readable and aligned for 8; then there may be at most 16 of them; then each in turn may be at most 32 bytes, and must be
readable. The first part of the result: 0 if all is well, 1 if something is not readable, 2 if there
are not aligned, too many, or one is too long (Agave's `UnalignedPointer` and `BadSeeds`, which end the program). -/
def readSeeds (p : Program) (mem : ByteArray) (input : Input) (addr count : UInt64) : UInt64 × Array ByteArray := Id.run do
  let none_ : Array ByteArray := Array.emptyWithCapacity 0
  if count > 0x1000000 || (count > 0 && !(Wire.ok (locate p input addr (16 * count).toNat false))) then
    return (1, none_)
  if count > 0 && !(p.aligned addr 8) then
    return (2, none_)
  if count > 16 then
    return (2, none_)
  let mut out : Array ByteArray := Array.emptyWithCapacity 16
  for i in [0:min count.toNat 16] do
    match readBytes p mem input (addr + 16 * i.toUInt64) 16 with
    | none => return (1, none_)
    | some pair =>
      if Wire.u64 pair 8 > 32 then
        return (2, none_)
      match readBytes p mem input (Wire.u64 pair 0) (Wire.u64 pair 8) with
      | none => return (1, none_)
      | some bytes => out := out.push bytes
  return (0, out)

/-- Whether `[a, a + an)` and `[b, b + bn)` overlap: Agave's `is_nonoverlapping`, negated. -/
def overlaps (a an b bn : UInt64) : Bool :=
  if a > b then a - b < bn else b - a < an

/-- Whether any two of the buffers a system call writes overlap, as Agave checks them (`translate_mut!`,
which then ends the program with `CopyOverlapping`): a buffer of no bytes overlaps nothing. -/
def anyOverlap (buffers : Array (UInt64 × UInt64)) : Bool := Id.run do
  for hi : i in [0:buffers.size] do
    for hj : j in [0:i] do
      let (a, an) := buffers[i]'hi.upper
      let (b, bn) := buffers[j]'(Nat.lt_trans hj.upper hi.upper)
      if an != 0 && bn != 0 && overlaps a an b bn then
        return true
  return false

/-- The instruction a program wants to send: callee, account references (each an address, and flags
with bit 1 = signer, bit 2 = writable), data. -/
structure Call where
  programId : ByteArray
  refs : Array (ByteArray × UInt64)
  data : ByteArray

/-- Reads the instruction argument of a call. The two calling conventions
describe the same thing with different layouts:

* C (`SolInstruction`): address of the program id; address and count of 16-byte
  account entries, each the address of a key followed by `is_writable`,
  `is_signer`; address and length of the data.
* Rust (`Instruction`): a vector of 34-byte account entries (the key itself,
  then `is_signer`, `is_writable`), a vector of data bytes, then the program
  id inline. A vector is address, capacity, length. -/
def readCall (p : Program) (mem : ByteArray) (input : Input) (addr : UInt64) (rust : Bool) : Option Call := Id.run do
  let mut refs : Array (ByteArray × UInt64) := Array.emptyWithCapacity 8
  -- (Agave reads the instruction as a typed value, aligned for 8, and the C account entries as an array of them)
  if !(p.aligned addr 8) then
    return none
  if rust then
    match readBytes p mem input addr 80 with
    | none => return none
    | some head =>
      let count := Wire.u64 head 16
      if count > 255 then
        return none
      match readBytes p mem input (Wire.u64 head 0) (34 * count), readBytes p mem input (Wire.u64 head 24) (Wire.u64 head 40) with
      | some entries, some data =>
        for i in [0:count.toNat] do
          refs := refs.push (entries.extract (34 * i) (34 * i + 32),
            (if Wire.u8 entries (34 * i + 32) != 0 then 2 else 0) ||| (if Wire.u8 entries (34 * i + 33) != 0 then 4 else 0))
        return some ⟨head.extract 48 80, refs, data⟩
      | _, _ => return none
  match readBytes p mem input addr 40 with
  | none => return none
  | some head =>
    let count := Wire.u64 head 16
    if count > 255 || (count > 0 && !(p.aligned (Wire.u64 head 8) 8)) then
      return none
    match readBytes p mem input (Wire.u64 head 0) 32, readBytes p mem input (Wire.u64 head 24) (Wire.u64 head 32) with
    | some programId, some data =>
      for i in [0:count.toNat] do
        match readBytes p mem input (Wire.u64 head 8 + 16 * i.toUInt64) 16 with
        | none => return none
        | some entry =>
          match readBytes p mem input (Wire.u64 entry 0) 32 with
          | none => return none
          | some key => refs := refs.push (key, (if Wire.u8 entry 9 != 0 then 2 else 0) ||| (if Wire.u8 entry 8 != 0 then 4 else 0))
      return some ⟨programId, refs, data⟩
    | _, _ => return none

/-- An account view as the caller wrote it, before the runtime has looked past its key.

* C (`SolAccountInfo`, 56 bytes): addresses of the key and the balance, the
  data's length and address, the address of the owner.
* Rust (`AccountInfo`, 48 bytes): the address of the key, an
  `Rc<RefCell<&mut u64>>` for the balance, an `Rc<RefCell<&mut [u8]>>` for the
  data, the address of the owner. An `Rc` points at two reference counts and
  the cell's borrow flag; what the cell holds starts 24 bytes in. So the
  balance is reached through two pointers, and the data's address and length
  sit in the caller's heap, where a resize has to be written back. -/
structure View where
  key : ByteArray
  keyAddr : UInt64
  ownerAddr : UInt64
  /-- where the view itself is -/
  at_ : UInt64
  /-- C: the balance's address. Rust: the `Rc` box of the cell that holds it. -/
  lamports : UInt64
  /-- C: the data's address. Rust: the `Rc` box of the cell that holds the data's address and length. -/
  data : UInt64
  deriving Inhabited

/-- Reads the caller's account views as Agave does before it looks at any one account
(`translate_account_infos`): the array, which may not reach into the input (where a callee could change
it) and holds at most 255 views; then every view's key. 0 and the views; 1 if the array is refused (before
the runtime charges for it); 2 if a key is not readable (after). -/
def readViews (p : Program) (mem : ByteArray) (input : Input) (addr count : UInt64) (rust : Bool) : UInt64 × Array View := Id.run do
  let size : UInt64 := if rust then 48 else 56
  if count > 0x1000000 || addr >= inputStart || count * size >= inputStart - addr then
    return (1, #[])
  if count > 0 && !(p.aligned addr 8) then
    return (1, #[])
  match readBytes p mem input addr (count * size) with
  | none => return (1, #[])
  | some raw =>
    if count > 255 then
      return (1, #[])
    let mut out : Array View := Array.emptyWithCapacity count.toNat
    for i in [0:count.toNat] do
      let o := size.toNat * i
      let keyAddr := Wire.u64 raw o
      match readBytes p mem input keyAddr 32 with
      | none => return (2, #[])
      | some key =>
        out := out.push (if rust then ⟨key, keyAddr, Wire.u64 raw (o + 24), addr + size * i.toUInt64, Wire.u64 raw (o + 8), Wire.u64 raw (o + 16)⟩
          else ⟨key, keyAddr, Wire.u64 raw (o + 32), addr + size * i.toUInt64, Wire.u64 raw (o + 8), Wire.u64 raw (o + 24)⟩)
    return (0, out)

/-- The first of the caller's views of the account with address `key`, if it has one. -/
def findView (views : Array View) (key : ByteArray) : Option View := Id.run do
  for hi : i in [0:views.size] do
    let v := views[i]'(hi.upper)
    if v.key == key then
      return some v
  return none

/-- The caller's view of an account once the runtime has checked it: where in its memory the balance,
the owner and the data live, the data's length, and where it keeps that length. -/
structure Info where
  key : ByteArray
  lamportsAddr : UInt64
  dataLen : UInt64
  dataAddr : UInt64
  ownerAddr : UInt64
  lenAddr : UInt64
  deriving Inhabited

/-- No view: for an account that needs none. -/
def Info.none : Info := ⟨ByteArray.empty, 0, 0, 0, 0, 0⟩

/-- Where the runtime laid out the transaction's account `index` in the input of a caller given the
accounts `callerMetas` (Agave's `SerializedAccountMetadata`): the addresses of its key, owner, balance and
data. `original` is how long its data was when the caller started. -/
def placeIn (input : Input) (callerMetas : Array Meta) (index original : Nat) (packed : Bool) : Option (UInt64 × UInt64 × UInt64 × UInt64) := Id.run do
  -- The first reference to `index` is the one laid out (a later one is a repeat), after one zone for each
  -- account named before it, counted once each: the accounts seen so far are bits of four words (the
  -- indexes of a transaction's accounts are below 256; any other is looked for among those before it).
  let mut k := 0
  let mut seen0 : UInt64 := 0
  let mut seen1 : UInt64 := 0
  let mut seen2 : UInt64 := 0
  let mut seen3 : UInt64 := 0
  for hi : i in [0:callerMetas.size] do
    let x := (callerMetas[i]'(hi.upper)).index
    if x == index then
      -- (k counts accounts among the i before this one, so it is never above i: the two tests of `k ≤ i`
      -- always pass, and are there for the compiler, to bound `k`)
      if k ≤ i then
        if h : 4 * k < input.zones.size then
          let data := inputStart + input.zones[4 * k]'h
          return if packed then some (data - 48, data + original.toUInt64, data - 16, data)
            else some (data - 80, data - 48, data - 16, data)
      return none
    let mut fresh := false
    if x < 256 then
      let bit : UInt64 := (1 : UInt64) <<< (x % 64).toUInt64
      let w := x / 64
      let seen := if w == 0 then seen0 else if w == 1 then seen1 else if w == 2 then seen2 else seen3
      if seen &&& bit == 0 then
        fresh := true
        if w == 0 then seen0 := seen0 ||| bit
        else if w == 1 then seen1 := seen1 ||| bit
        else if w == 2 then seen2 := seen2 ||| bit
        else seen3 := seen3 ||| bit
    else
      fresh := !(isRepeat callerMetas i)
    if fresh && k ≤ i then
      k := k + 1
  return none

/-- Agave's check of the view `v` of an account it laid out at `keyAt`, `ownerAt`, `lamportsAt`,
`dataAt` (`CallerAccount::from_account_info` and `from_sol_account_info`, with
`syscall_parameter_address_restrictions`): the view must name the account's own key, owner, balance and data
in the input; the cells of a Rust view, and where the length is kept, may not be in the input; the data may
not be longer than the account may grow to (`room`). 0 and the view resolved; 1 if an address is wrong
(`InvalidPointer`), 2 if memory is not there to read or write, 3 if the data is too long (`InvalidRealloc`). -/
def resolveView (p : Program) (mem : ByteArray) (plain : Input) (v : View) (rust : Bool)
    (keyAt ownerAt lamportsAt dataAt : UInt64) (room : Nat) : UInt64 × Info := Id.run do
  if v.keyAddr != keyAt || v.ownerAddr != ownerAt then
    return (1, Info.none)
  let mut lenAddr := v.at_ + 16
  if rust then
    let cell := v.lamports + 24
    if !(p.aligned cell 8) then
      return (2, Info.none)
    match readBytes p mem plain cell 8 with
    | none => return (2, Info.none)
    | some balance =>
      if cell >= inputStart || Wire.u64 balance 0 != lamportsAt then
        return (1, Info.none)
  else if v.lamports != lamportsAt || v.data != dataAt then
    return (1, Info.none)
  if !(p.aligned lamportsAt 8) || !(Wire.ok (writable p plain lamportsAt 8)) || !(Wire.ok (writable p plain ownerAt 32)) then
    return (2, Info.none)
  if rust then
    let cell := v.data + 24
    if cell >= inputStart then
      return (1, Info.none)
    if !(p.aligned cell 8) then
      return (2, Info.none)
    match readBytes p mem plain cell 16 with
    | none => return (2, Info.none)
    | some slice =>
      if Wire.u64 slice 0 != dataAt then
        return (1, Info.none)
    lenAddr := cell + 8
  if lenAddr >= inputStart then
    return (1, Info.none)
  if !(Wire.ok (writable p plain lenAddr 8)) then
    return (2, Info.none)
  match readBytes p mem plain lenAddr 8 with
  | none => return (2, Info.none)
  | some raw =>
    let len := Wire.u64 raw 0
    if len > room.toUInt64 then
      return (3, Info.none)
    if !(Wire.ok (writable p plain dataAt len)) then
      return (2, Info.none)
    return (0, ⟨v.key, lamportsAt, len, dataAt, ownerAt, lenAddr⟩)

/-- The addresses a caller can sign for because it derives them from seeds (Agave's `translate_signers`):
`seedsLen` signers at `seedsAddr`, each an array of seeds. The state comes back stopped if they cannot be
read or derive nothing. -/
def signerAddresses (p : Program) (mem : ByteArray) (input : Input) (st : State) (callerId : ByteArray)
    (seedsAddr seedsLen : UInt64) : State × Array ByteArray := Id.run do
  let mut derived : Array ByteArray := Array.emptyWithCapacity 2
  if seedsLen > 0 && !(p.aligned seedsAddr 8) then
    return (st.stop runtimeError "ProgramFailedToComplete", derived)
  if seedsLen > 16 then
    return (st.stop invalidSeeds "too many signers", derived)
  for i in [0:seedsLen.toNat] do
    match readBytes p mem input (seedsAddr + 16 * i.toUInt64) 16 with
    | none => return (st.stop accessViolation "signer seeds are not readable", derived)
    | some pair =>
      if Wire.u64 pair 8 > 0 && !(p.aligned (Wire.u64 pair 0) 8) then
        return (st.stop runtimeError "ProgramFailedToComplete", derived)
      match readSlices p mem input (Wire.u64 pair 0) (Wire.u64 pair 8) with
      | none => return (st.stop accessViolation "signer seeds are not readable", derived)
      | some seeds =>
        match createProgramAddress seeds callerId with
        | none => return (st.stop invalidSeeds "", derived)
        | some address => derived := derived.push address
  return (st, derived)

/-- The accounts a callee is given (Agave's `prepare_next_cpi_instruction`): each reference checked against
what the caller holds or `derived` lets it sign for, the program called among the caller's accounts,
and a reference repeated with different rights given the union of them. The state comes back stopped at
the first that fails. -/
def calleeMetas (st : State) (call : Call) (callerMetas : Array Meta) (derived : Array ByteArray) : State × Array Meta := Id.run do
  let mut metas : Array Meta := Array.emptyWithCapacity call.refs.size
  for ref in call.refs do
    let (key, flags) := ref
    let index := findAccount st.accounts key
    if index == notFound then
      return (st.stop missingAccount (Base58.encode key), metas)
    let held := rights callerMetas index
    let mut maySign := held &&& 2 != 0
    for d in derived do
      if d == key then
        maySign := true
    let wantSign := flags &&& 2 != 0
    let wantWrite := flags &&& 4 != 0
    if held == 0 then
      return (st.stop missingAccount (Base58.encode key), metas)
    if (wantSign && !maySign) || (wantWrite && held &&& 4 == 0) then
      return (st.stop privilegeEscalation (Base58.encode key), metas)
    metas := metas.push ⟨index, wantSign, wantWrite⟩
  -- the program called must be one of the caller's own accounts, not only the transaction's
  let program := findAccount st.accounts call.programId
  if program == notFound || rights callerMetas program == 0 then
    return (st.stop unknownProgram (Base58.encode call.programId), metas)
  let asked := metas
  metas := Array.emptyWithCapacity asked.size
  for mt in asked do
    let r := rights asked mt.index
    metas := metas.push ⟨mt.index, r &&& 2 != 0, r &&& 4 != 0⟩
  return (st, metas)

/-- The view of each account a callee is given, checked against the account (Agave's
`translate_accounts_common`): one for each of `metas`, `Info.none` for a repeat or a program, charging
for each as Agave does. The state comes back stopped if a view is refused or the budget runs out. -/
def checkViews (p : Program) (mem : ByteArray) (input plain : Input) (st0 : State) (budget : UInt64)
    (views : Array View) (metas callerMetas : Array Meta) (entry : Array Account) (rust : Bool) : State × Array Info := Id.run do
  let mut st := st0
  let mut infos : Array Info := Array.emptyWithCapacity metas.size
  for hi : i in [0:metas.size] do
    let index := (metas[i]'(hi.upper)).index
    let account := accountOf st.accounts index
    if isRepeat metas i then
      infos := infos.push Info.none
    else if account.executable then
      st := st.charge (account.data.size.toUInt64 / 250)
      if st.units > budget then
        return ({ st with units := budget, status := meterExceeded }, infos)
      infos := infos.push Info.none
    else
      match findView views account.key with
      | none => return (st.stop missingAccount (Base58.encode account.key), infos)
      | some v =>
        let original := (accountOf entry index).data.size
        match placeIn input callerMetas index original p.packed with
        | none => return (st.stop missingAccount (Base58.encode account.key), infos)
        | some (keyAt, ownerAt, lamportsAt, dataAt) =>
          let (why, info) := resolveView p mem plain v rust keyAt ownerAt lamportsAt dataAt
            (if p.packed then original else original + maxGrowth)
          if why == 3 then
            return (st.stop invalidRealloc "", infos)
          if why == 1 then
            return (st.stop runtimeError "ProgramFailedToComplete", infos)
          if why != 0 then
            return (st.stop accessViolation "an account view points outside the caller's memory", infos)
          st := st.charge (info.dataLen / 250)
          if st.units > budget then
            return ({ st with units := budget, status := meterExceeded }, infos)
          infos := infos.push info
  return (st, infos)

/-- The caller may have changed its accounts since it started: the account store brought up to date from
the views `infos` (Agave's `update_callee_account`), or stopped at a change the rules forbid. -/
def syncViews (p : Program) (mem : ByteArray) (plain : Input) (st0 : State) (callerId : ByteArray)
    (metas callerMetas : Array Meta) (infos : Array Info) : State := Id.run do
  let mut st := st0
  for hi : i in [0:metas.size] do
    let index := (metas[i]'(hi.upper)).index
    if ha : !(isRepeat metas i) ∧ index < st.accounts.size ∧ i < infos.size then
      let account := st.accounts[index]'(ha.2.1)
      let info := infos[i]'(ha.2.2)
      -- Usually the caller has changed nothing since the account was last brought up to date, and
      -- its view holds exactly what the account does: seen by comparing in place, nothing copied.
      if !account.executable && !(info.dataLen == account.data.size.toUInt64 && account.owner.size == 32
          && holds p mem plain info.lamportsAddr (Wire.putU64 (ByteArray.emptyWithCapacity 8) account.lamports)
          && holds p mem plain info.ownerAddr account.owner && holds p mem plain info.dataAddr account.data) then
        match readBytes p mem plain info.lamportsAddr 8, readBytes p mem plain info.ownerAddr 32,
            readBytes p mem plain info.dataAddr info.dataLen with
        | some balance, some owner, some data =>
          let lamports := Wire.u64 balance 0
          let why := changeError callerId (rights callerMetas index &&& 4 != 0) account lamports owner data
          if why != "" then
            return st.stop accountRule why
          st := { st with accounts := st.accounts.set index { account with lamports := lamports, owner := owner, data := data } ha.2.1 }
        | _, _, _ => return st.stop accessViolation "an account view points outside the caller's memory"
  return st

-- ---------------------------------------------------------------- the input
--
-- A program receives its accounts, instruction data and own address in one
-- buffer, laid out the way Solana's loader does (the "aligned" format).

/-- Bytes an account occupies in the input: header, data, room to grow, alignment, rent epoch. -/
@[inline] def accountSpan (dataLen : Nat) : Nat :=
  let end_ := dataLen + 10343
  end_ - end_ % 8

/-- Where each account's data lies in the input of `programId` (see `Input`), for either layout. -/
def zonesOf (accounts : Array Account) (metas : Array Meta) (repeated : Array Bool) (programId : ByteArray) (packed : Bool) : Array UInt64 := Id.run do
  let mut zones : Array UInt64 := Array.emptyWithCapacity (4 * metas.size)
  let mut o : UInt64 := 8
  for hi : i in [0:metas.size] do
    let mt := metas[i]'(hi.upper)
    if (if h : i < repeated.size then repeated[i] else false) then
      o := o + (if packed then 1 else 8)
    else
      let a := accountOf accounts mt.index
      let size := a.data.size.toUInt64
      let start := o + (if packed then 51 else 88)
      zones := (((zones.push start).push size).push (if packed then size else size + 10240)).push
        (if !mt.writable then 1 else if a.owner != programId then 2 else 0)
      o := if packed then start + size + 41 else o + (accountSpan a.data.size).toUInt64
  return zones

/-- The input as the first loader's programs expect it: the same fields in
another order, back to back, with each account's data at its exact size. -/
def serializePacked (accounts : Array Account) (metas : Array Meta) (instruction programId : ByteArray) : ByteArray := Id.run do
  let mut b := Wire.putU64 (ByteArray.emptyWithCapacity 16384) metas.size.toUInt64
  for hi : i in [0:metas.size] do
    let mt := metas[i]'(hi.upper)
    let mut first := i
    for hj : j in [0:i] do
      if first == i && (metas[j]'(Nat.lt_trans hj.upper hi.upper)).index == mt.index then
        first := j
    if first != i then
      b := b.push first.toUInt8
    else
      let a := accountOf accounts mt.index
      b := b.push 0xff
      b := b.push (if mt.signer then 1 else 0)
      b := b.push (if mt.writable then 1 else 0)
      b := b ++ a.key
      b := Wire.putU64 b a.lamports
      b := Wire.putU64 b a.data.size.toUInt64
      b := b ++ a.data
      b := b ++ a.owner
      b := b.push (if a.executable then 1 else 0)
      b := Wire.putU64 b 0xFFFFFFFFFFFFFFFF
  b := Wire.putU64 b instruction.size.toUInt64
  b := b ++ instruction
  return b ++ programId

def serializeOnto (b0 : ByteArray) (accounts : Array Account) (metas : Array Meta) (instruction programId : ByteArray) : ByteArray := Id.run do
  let mut b := Wire.putU64 b0 metas.size.toUInt64
  for hi : i in [0:metas.size] do
    let mt := metas[i]'(hi.upper)
    -- an account referenced twice is serialized once; later mentions point at the first
    let mut first := i
    for hj : j in [0:i] do
      if first == i && (metas[j]'(Nat.lt_trans hj.upper hi.upper)).index == mt.index then
        first := j
    if first != i then
      b := zeros (b.push first.toUInt8) 7
    else
      let a := accountOf accounts mt.index
      b := b.push 0xff
      b := b.push (if mt.signer then 1 else 0)
      b := b.push (if mt.writable then 1 else 0)
      b := b.push (if a.executable then 1 else 0)
      b := zeros b 4
      b := b ++ a.key
      b := b ++ a.owner
      b := Wire.putU64 b a.lamports
      b := Wire.putU64 b a.data.size.toUInt64
      b := b ++ a.data
      -- (room for the account to grow, and alignment: between 10,240 and 10,247 zeros)
      b := Fast.pushZeros b (accountSpan a.data.size - 88 - a.data.size - 8)
      b := Wire.putU64 b 0xFFFFFFFFFFFFFFFF
  b := Wire.putU64 b instruction.size.toUInt64
  b := b ++ instruction
  return b ++ programId

def serialize (accounts : Array Account) (metas : Array Meta) (instruction programId : ByteArray) : ByteArray :=
  serializeOnto (ByteArray.emptyWithCapacity 16384) accounts metas instruction programId

/-- What follows the program's own address in its input once accounts' addresses are given to it (SIMD-0449):
zeros to the next multiple of eight bytes, then for each account the instruction names (twice for one named
twice) the address of its record in the program's memory, where the input starts at 0x400000000. -/
def pointers (accounts : Array Account) (metas : Array Meta) (instruction : ByteArray) : ByteArray := Id.run do
  let mut at_ : Array UInt64 := Array.emptyWithCapacity metas.size
  let mut o : UInt64 := 8
  for hi : i in [0:metas.size] do
    let mt := metas[i]'(hi.upper)
    let mut first := i
    for hj : j in [0:i] do
      if first == i && (metas[j]'(Nat.lt_trans hj.upper hi.upper)).index == mt.index then
        first := j
    if first != i then
      at_ := at_.push (if h : first < at_.size then at_[first] else 0)
      o := o + 8
    else
      at_ := at_.push (0x400000000 + o)
      o := o + (accountSpan (accountOf accounts mt.index).data.size).toUInt64
  let size := o + 8 + instruction.size.toUInt64 + 32
  let mut b := Fast.pushZeros (ByteArray.emptyWithCapacity (8 * metas.size + 8)) ((8 - size % 8) % 8).toNat
  for a in at_ do
    b := Wire.putU64 b a
  return b

/-- How many bytes `serialize` will produce. -/
def serializedSize (accounts : Array Account) (metas : Array Meta) (repeated : Array Bool) (instruction : ByteArray) : UInt64 := Id.run do
  let mut size : UInt64 := 8
  for hi : i in [0:metas.size] do
    size := size + (if (if h : i < repeated.size then repeated[i] else false) then 8 else (accountSpan (accountOf accounts (metas[i]'(hi.upper)).index).data.size).toUInt64)
  return size + 8 + instruction.size.toUInt64 + 32

end Sbpf
