/-! # What the compiler does in one instruction

Everything in this file is defined in plain Lean, and that definition is
what each function *means*: it is what the official toolchain runs, and
what the tests hold `leanc` to. `leanc` does not compile these bodies. It
knows the functions by name and puts a few machine instructions in the
place of each call:

* reading and writing numbers of 2, 4 and 8 bytes in a byte array (one
  `mov`, where the Lean reads or writes a byte at a time);
* the high half of a 64 × 64-bit product (one `mul`);
* the product, sum and difference of numbers of six words modulo another (BLS12-381's field): a call
  to a routine of a few hundred bytes written for each;
* **vector instructions** (AVX-512): a vector of bytes is treated as a file of
  64-byte registers, and `add32 f 3 1 2` adds registers 1 and 2 into
  register 3, sixteen 32-bit numbers at once, in place. The register
  numbers must be written out as literals (after inlining), because they
  become the instruction's addresses.

Not every processor has the vector instructions. `wide` says whether this
one does; code asks it once and takes a portable path otherwise. Under the
official toolchain `wide` is simply true: the definitions below can do
everything. For the same reason each vector operation has a twin under
`Fast.Ref` that `leanc` compiles as ordinary Lean, so that a test can print
the same thing on any machine. -/

namespace Fast

@[inline] def byte (b : ByteArray) (o : Nat) : UInt64 := if h : o < b.size then b[o].toUInt64 else 0

/-- Two bytes at `o`, least significant first; bytes past the end count as zero. -/
def le16 (b : ByteArray) (o : Nat) : UInt64 := byte b o ||| (byte b (o + 1) <<< 8)

/-- Four bytes at `o`, least significant first; bytes past the end count as zero. -/
def le32 (b : ByteArray) (o : Nat) : UInt64 :=
  byte b o ||| (byte b (o + 1) <<< 8) ||| (byte b (o + 2) <<< 16) ||| (byte b (o + 3) <<< 24)

/-- Eight bytes at `o`, least significant first; bytes past the end count as zero. -/
def le64 (b : ByteArray) (o : Nat) : UInt64 := Id.run do
  let mut v : UInt64 := 0
  for i in [0:8] do
    v := v ||| (byte b (o + i) <<< (8 * i).toUInt64)
  return v

/-- Writes the low two bytes of `v` at `o`, which the caller proves inside the array. -/
def put16 (b : ByteArray) (o : Nat) (v : UInt64) (_h : o + 2 ≤ b.size := by omega) : ByteArray :=
  (b.set! o v.toUInt8).set! (o + 1) (v >>> 8).toUInt8

/-- Writes the low four bytes of `v` at `o`. -/
def put32 (b : ByteArray) (o : Nat) (v : UInt64) (_h : o + 4 ≤ b.size := by omega) : ByteArray := Id.run do
  let mut out := b
  for i in [0:4] do
    out := out.set! (o + i) (v >>> (8 * i).toUInt64).toUInt8
  return out

/-- Writes `v` at `o`, eight bytes. -/
def put64 (b : ByteArray) (o : Nat) (v : UInt64) (_h : o + 8 ≤ b.size := by omega) : ByteArray := Id.run do
  let mut out := b
  for i in [0:8] do
    out := out.set! (o + i) (v >>> (8 * i).toUInt64).toUInt8
  return out

/-- 1 for true, 0 for false, without a branch: a comparison leaves its answer in a register, and this is
that register. (Sums of many words carry or do not at the whim of the data; a branch on each carry is
guessed wrong half the time.) -/
def bit (b : Bool) : UInt64 := if b then 1 else 0

/-- Appends the low two bytes of `v`, least significant first. -/
def push16 (b : ByteArray) (v : UInt64) : ByteArray := (b.push v.toUInt8).push (v >>> 8).toUInt8

/-- Appends the low four bytes of `v`. -/
def push32 (b : ByteArray) (v : UInt64) : ByteArray := push16 (push16 b v) (v >>> 16)

/-- Appends `v`, eight bytes. -/
def push64 (b : ByteArray) (v : UInt64) : ByteArray := push32 (push32 b v) (v >>> 32)

/-- Appends `n` zero bytes. -/
def pushZeros (b : ByteArray) (n : Nat) : ByteArray := Id.run do
  let mut out := b
  for _ in [0:n] do
    out := out.push 0
  return out

/-- `n` zero bytes, in an array with room for `capacity` bytes. -/
def zeroed (n capacity : Nat) : ByteArray := pushZeros (ByteArray.emptyWithCapacity (if capacity > n then capacity else n)) n

/-- `zeroed n capacity`, for a program's memory at call depth `depth`. Compiled, the array the last run at
that depth gave back (`release`) is used again, and only the parts that may not be zeros are zeroed: the
first bytes that run said it wrote, and everything from `from_` on. -/
def scratch (n capacity depth from_ : Nat) : ByteArray := if depth == from_ then zeroed n capacity else zeroed n capacity

/-- Gives back a program's memory (`scratch`) at the end of the run at call depth `depth`, which wrote
nothing below `from_` (as `scratch` will be asked) at or past `dirty`. Returns 0. -/
def release (b : ByteArray) (depth dirty : Nat) : UInt64 := if b.size == depth + dirty then 0 else 0

/-- Whether the `n` bytes of `b` from `o` and the `n` bytes of `c` from `p` are the same; false if either
range leaves its array. (Compared where they lie, eight at a time.) -/
def sameAt (b : ByteArray) (o : Nat) (c : ByteArray) (p n : Nat) : Bool := Id.run do
  if o + n > b.size || p + n > c.size then
    return false
  for i in [0:n] do
    if b[o + i]! != c[p + i]! then
      return false
  return true

/-- How many bytes of `b` from `i` on are zero, looking no further than `stop` (or the end). -/
def zeroRun (b : ByteArray) (i stop : Nat) : Nat := Id.run do
  let mut n := 0
  while i + n < stop && i + n < b.size && b[i + n]! == 0 do
    n := n + 1
  return n

/-- How many bytes of `b` from `i` on are not zero, looking no further than `stop` (or the end). -/
def plainRun (b : ByteArray) (i stop : Nat) : Nat := Id.run do
  let mut n := 0
  while i + n < stop && i + n < b.size && b[i + n]! != 0 do
    n := n + 1
  return n

/-- The high 64 bits of the 128-bit product `a × b`. -/
def mulHi (a b : UInt64) : UInt64 :=
  let al := a &&& 0xFFFFFFFF
  let ah := a >>> 32
  let bl := b &&& 0xFFFFFFFF
  let bh := b >>> 32
  let mid := ((al * bl) >>> 32) + ((al * bh) &&& 0xFFFFFFFF) + ((ah * bl) &&& 0xFFFFFFFF)
  ah * bh + ((al * bh) >>> 32) + ((ah * bl) >>> 32) + (mid >>> 32)

/-- What the processor can do, as it reports it (CPUID leaf 7: `ebx` in the low half, `ecx` in the high
half), with the AVX-512 bits cleared if the operating system does not keep the wide registers.
Opaque, as `compiled` is: leanc puts the processor's own bits in its place, so no proof may rest on this
value. -/
opaque cpuBits : UInt64 := 0xFFFFFFFFFFFFFFFF

/-- AVX-512 with its byte, word, doubleword and quadword instructions at every width. -/
def wide : Bool := cpuBits &&& 0xC0030000 == 0xC0030000

/-- 52-bit multiply-and-add on eight lanes (AVX-512 IFMA). -/
def ifma : Bool := wide && cpuBits &&& 0x200000 != 0

/-- Is this machine code made by `leanc`? Code that has a vector form and a portable form takes the vector
one only when it is (`quick`): interpreted, the definitions below are far slower than the portable form.
Opaque: leanc makes it `true`, the official toolchain runs it as `false`, and Lean's kernel may not look
into it, so that no proof about code that only runs compiled can rest on that code never running. -/
opaque compiled : Bool := false

def quick : Bool := compiled && wide

/-- The SHA-256 instructions (with AVX2, which every processor that is given them for speed also has). -/
def sha : Bool := cpuBits &&& 0x20000020 == 0x20000020

/-- The shifts whose count is in any register (`shlx`, `shrx`, `sarx`: BMI2). -/
def anyShift : Bool := cpuBits &&& 0x100 != 0

/-- `mulx`, `shrx` and `bzhi` (BMI2): what Ed25519's field arithmetic (`Ed25519.Fe.Machine`) is made of. -/
def bmi2 : Bool := cpuBits &&& 0x100 != 0

/-- `mulx` (BMI2), and the additions that carry in either of two flags, `adcx` and `adox` (ADX): what
`mulMont6` is made of. -/
def adx : Bool := cpuBits &&& 0x80100 == 0x80100

-- ------------------------------------------------------- machine code made while the program runs
--
-- A program can write machine code and have the processor run it. These functions are the whole of that
-- door. Plain Lean has no such door, and here they do nothing: `codeReserve` answers 0 ("this machine will
-- not run code made here") and whoever asked carries on the way it would on such a machine.

/-- Sets aside `size` bytes of addresses for machine code, which read as zeros until written: their
address, or 0 if this machine will not run code made here. -/
def codeReserve (size : Nat) : UInt64 := if size == 0 then 0 else 0

/-- Writes `bytes` at `_at`, inside what `codeReserve` set aside, where the processor may then run them.
Returns `_at`, or 0 if it could not. -/
def codeWrite (_at : UInt64) (bytes : ByteArray) : UInt64 := if bytes.size == 0 then 0 else 0

/-- The eight bytes at `at_`, inside what `codeReserve` set aside. -/
def codeRead (at_ : UInt64) : UInt64 := if at_ == 0 then 0 else 0

/-- `lock cmpxchg` on the eight bytes at `at_` (a multiple of 8, inside what `codeReserve` set aside): if they
are `expected` they become `new`. Returns what they were (not `expected` if it could not). -/
def codeSwap (at_ expected new : UInt64) : UInt64 := if at_ == 0 then expected ^^^ 1 else (expected ^^^ 1) ||| (new &&& 0)

/-- Makes the memory for machine code now, with a directory of `entries` programs' code in it, so that the
processes forked from here on share it (`Sbpf.Program.translatedAs`): the directory's address, or 0 if this
machine will not run code made here. -/
def codeShare (entries : UInt64) : UInt64 := if entries == 0 then 0 else 0

/-- The directory `codeShare` made, or 0 if there is none (`_for` only keeps the call where it is made). -/
def codeShared (_for : UInt64) : UInt64 := if _for == 0 then 0 else 0

/-- Gives back the memory behind `size` bytes at `_at` (a whole number of pages, inside what `codeReserve`
set aside), which then read as zeros again. Returns `_at`, or 0 if it could not. -/
def codeDiscard (_at : UInt64) (size : Nat) : UInt64 := if size == 0 then 0 else 0

/-- Calls the code at `entry` (an address inside something `codeReserve` set aside) with the addresses of the
words of `cpu` and of the bytes of `mem` and `ro`, and returns `cpu` and `mem` as that code left them.
What the code does is up to whoever wrote its bytes; all this promises is that nothing but `cpu` and
`mem` is changed. -/
def run (entry : UInt64) (cpu : Array UInt64) (mem : ByteArray) (ro : ByteArray) : Array UInt64 × ByteArray :=
  if entry == 0 || ro.size == 0 then (cpu, mem) else (cpu, mem)

-- ------------------------------------------------------- a memory outside the language
--
-- Some answers are expensive, a function of 32 bytes alone, and asked for again and again (is this hash
-- a point on the curve?). `leanc` keeps a table of them for as long as the program runs. A pure function
-- cannot have such a table, so in plain Lean these remember nothing: `remembered` answers 0 and the
-- caller works the answer out, every time. The rule that keeps the two the same: only ever `remember`
-- under a key a value that the key alone determines.

/-- What was last noted under `key` (32 bytes that are already well mixed: a hash, an address), or 0. -/
def remembered (key : ByteArray) : UInt64 := if key.size == 32 then 0 else 0

/-- Notes `value` (not 0) under `key`, and returns it. -/
def remember (key : ByteArray) (value : UInt64) : UInt64 := if key.size == 32 then value else value

/-- Its argument. Written where a local is defined (`let mut pc := Fast.hotNat 0`), it tells `leanc` that
this is one of the few values an inner loop turns on, to be kept in a processor register rather than in
memory; `leanc` otherwise picks by counting uses, which says little about a loop with a hundred branches. -/
def hot (x : UInt64) : UInt64 := x
def hotNat (x : Nat) : Nat := x

-- ------------------------------------------------------------ the vector operations, as Lean

namespace Ref

/-- The writes above without the proof, for the definitions here, which `leanc` does not compile into the
client: written byte by byte, past the end changing nothing. -/
def put16 (b : ByteArray) (o : Nat) (v : UInt64) : ByteArray := (b.set! o v.toUInt8).set! (o + 1) (v >>> 8).toUInt8
def put32 (b : ByteArray) (o : Nat) (v : UInt64) : ByteArray := put16 (put16 b o v) (o + 2) (v >>> 16)
def put64 (b : ByteArray) (o : Nat) (v : UInt64) : ByteArray := put32 (put32 b o v) (o + 4) (v >>> 32)

/-- SHA-256's round constants: the first 32 bits of the fractional parts of the cube roots of the first
64 primes. -/
def sha256K : Vector UInt32 64 := #v[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

@[inline] def rotr32 (x : UInt32) (n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

/-- SHA-256's compression function (FIPS 180-4), over `blocks` 64-byte blocks of `data` from `off`.
`state` is the eight working words h0 to h7, four bytes each, least significant byte first. -/
def sha256Blocks (state0 : ByteArray) (data : ByteArray) (off blocks : Nat) : ByteArray := Id.run do
  -- (the state's eight words and every block must be there)
  if h : 32 ≤ state0.size ∧ blocks ≤ data.size / 64 ∧ off ≤ data.size - 64 * blocks then
    let mut hs : Vector UInt32 8 := Vector.replicate 8 0
    for hk : k in [0:8] do
      have : k < 8 := hk.upper
      hs := hs.set k (le32 state0 (4 * k)).toUInt32
    for hb : block in [0:blocks] do
      have : block < blocks := hb.upper
      let mut w : Vector UInt32 64 := Vector.replicate 64 0
      for hi : i in [0:16] do
        have : i < 16 := hi.upper
        w := w.set i (data[off + 64 * block + 4 * i].toUInt32 <<< 24 |||
          data[off + 64 * block + 4 * i + 1].toUInt32 <<< 16 |||
          data[off + 64 * block + 4 * i + 2].toUInt32 <<< 8 ||| data[off + 64 * block + 4 * i + 3].toUInt32)
      for hi : i in [16:64] do
        have : i < 64 := hi.upper
        let w15 := w[i - 15]
        let w2 := w[i - 2]
        let s0 := rotr32 w15 7 ^^^ rotr32 w15 18 ^^^ (w15 >>> 3)
        let s1 := rotr32 w2 17 ^^^ rotr32 w2 19 ^^^ (w2 >>> 10)
        w := w.set i (w[i - 16] + s0 + w[i - 7] + s1)
      let mut a := hs[0]
      let mut b := hs[1]
      let mut c := hs[2]
      let mut d := hs[3]
      let mut e := hs[4]
      let mut f := hs[5]
      let mut g := hs[6]
      let mut h := hs[7]
      for hi : i in [0:64] do
        have : i < 64 := hi.upper
        let s1 := rotr32 e 6 ^^^ rotr32 e 11 ^^^ rotr32 e 25
        let ch := (e &&& f) ^^^ (~~~e &&& g)
        let t1 := h + s1 + ch + sha256K[i] + w[i]
        let s0 := rotr32 a 2 ^^^ rotr32 a 13 ^^^ rotr32 a 22
        let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
        let t2 := s0 + maj
        h := g
        g := f
        f := e
        e := d + t1
        d := c
        c := b
        b := a
        a := t1 + t2
      hs := #v[hs[0] + a, hs[1] + b, hs[2] + c, hs[3] + d, hs[4] + e, hs[5] + f, hs[6] + g, hs[7] + h]
    let mut out := ByteArray.emptyWithCapacity state0.size
    for x in hs.toArray do
      out := push32 out x.toUInt64
    return out ++ state0.extract 32 state0.size
  else
    return state0

def add32 (f : ByteArray) (d a b : Nat) : ByteArray := Id.run do
  let mut out := f
  for i in [0:16] do
    out := put32 out (64 * d + 4 * i) (le32 out (64 * a + 4 * i) + le32 out (64 * b + 4 * i))
  return out

def xor (f : ByteArray) (d a b : Nat) : ByteArray := Id.run do
  let mut out := f
  for i in [0:8] do
    out := put64 out (64 * d + 8 * i) (le64 out (64 * a + 8 * i) ^^^ le64 out (64 * b + 8 * i))
  return out

def and (f : ByteArray) (d a b : Nat) : ByteArray := Id.run do
  let mut out := f
  for i in [0:8] do
    out := put64 out (64 * d + 8 * i) (le64 out (64 * a + 8 * i) &&& le64 out (64 * b + 8 * i))
  return out

/-- Each of sixteen 32-bit numbers rotated right by `n` bits (0 to 31). -/
def ror32 (f : ByteArray) (d a n : Nat) : ByteArray := Id.run do
  let mut out := f
  for i in [0:16] do
    let x := le32 out (64 * a + 4 * i)
    out := put32 out (64 * d + 4 * i) (if n % 32 == 0 then x else (x >>> (n % 32).toUInt64) ||| (x <<< (32 - n % 32).toUInt64))
  return out

def add16 (f : ByteArray) (d a b : Nat) : ByteArray := Id.run do
  let mut out := f
  for i in [0:32] do
    out := put16 out (64 * d + 2 * i) (le16 out (64 * a + 2 * i) + le16 out (64 * b + 2 * i))
  return out

def sub16 (f : ByteArray) (d a b : Nat) : ByteArray := Id.run do
  let mut out := f
  for i in [0:32] do
    out := put16 out (64 * d + 2 * i) (le16 out (64 * a + 2 * i) + 0x10000 - le16 out (64 * b + 2 * i))
  return out

def add64 (f : ByteArray) (d a b : Nat) : ByteArray := Id.run do
  let mut out := f
  for i in [0:8] do
    out := put64 out (64 * d + 8 * i) (le64 out (64 * a + 8 * i) + le64 out (64 * b + 8 * i))
  return out

/-- Each of eight 64-bit numbers shifted right by `n` bits (0 to 63). -/
def srl64 (f : ByteArray) (d a n : Nat) : ByteArray := Id.run do
  let mut out := f
  for i in [0:8] do
    out := put64 out (64 * d + 8 * i) (le64 out (64 * a + 8 * i) >>> n.toUInt64)
  return out

def sll64 (f : ByteArray) (d a n : Nat) : ByteArray := Id.run do
  let mut out := f
  for i in [0:8] do
    out := put64 out (64 * d + 8 * i) (le64 out (64 * a + 8 * i) <<< n.toUInt64)
  return out

def low52 : UInt64 := 0xFFFFFFFFFFFFF

/-- On each of eight lanes: `acc` plus the low 52 bits of the product of the low 52 bits of `a` and of `b`. -/
def madd52lo (f : ByteArray) (d acc a b : Nat) : ByteArray := Id.run do
  let mut out := f
  for i in [0:8] do
    let x := le64 out (64 * a + 8 * i) &&& low52
    let y := le64 out (64 * b + 8 * i) &&& low52
    out := put64 out (64 * d + 8 * i) (le64 out (64 * acc + 8 * i) + ((x * y) &&& low52))
  return out

/-- The same with the next 52 bits of the product (bits 52 to 103). -/
def madd52hi (f : ByteArray) (d acc a b : Nat) : ByteArray := Id.run do
  let mut out := f
  for i in [0:8] do
    let x := le64 out (64 * a + 8 * i) &&& low52
    let y := le64 out (64 * b + 8 * i) &&& low52
    out := put64 out (64 * d + 8 * i) (le64 out (64 * acc + 8 * i) + ((((mulHi x y) <<< 12) ||| ((x * y) >>> 52)) &&& low52))
  return out

def move (f : ByteArray) (d a : Nat) : ByteArray := f.copySlice (64 * a) f (64 * d) 64

/-- Sixteen copies of the low 32 bits of `x`. -/
def set32 (f : ByteArray) (d : Nat) (x : UInt64) : ByteArray := Id.run do
  let mut out := f
  for i in [0:16] do
    out := put32 out (64 * d + 4 * i) x
  return out

def add32x3 (f : ByteArray) (d a b c : Nat) : ByteArray := Id.run do
  let mut out := f
  for i in [0:16] do
    out := put32 out (64 * d + 4 * i) (le32 out (64 * a + 4 * i) + le32 out (64 * b + 4 * i) + le32 out (64 * c + 4 * i))
  return out

def xorRor32 (f : ByteArray) (d a b n : Nat) : ByteArray := Id.run do
  let mut out := f
  for i in [0:16] do
    let x := le32 out (64 * a + 4 * i) ^^^ le32 out (64 * b + 4 * i)
    out := put32 out (64 * d + 4 * i) (if n % 32 == 0 then x else (x >>> (n % 32).toUInt64) ||| (x <<< (32 - n % 32).toUInt64))
  return out

/-- In each quarter of the register (four 32-bit numbers): the first two of `a` and of `b`, alternating. -/
def unpackLow32 (f : ByteArray) (d a b : Nat) : ByteArray := Id.run do
  let x := f.extract (64 * a) (64 * a + 64)
  let y := f.extract (64 * b) (64 * b + 64)
  let mut out := f
  for q in [0:4] do
    out := put32 out (64 * d + 16 * q) (le32 x (16 * q))
    out := put32 out (64 * d + 16 * q + 4) (le32 y (16 * q))
    out := put32 out (64 * d + 16 * q + 8) (le32 x (16 * q + 4))
    out := put32 out (64 * d + 16 * q + 12) (le32 y (16 * q + 4))
  return out

/-- The same with the last two of each quarter. -/
def unpackHigh32 (f : ByteArray) (d a b : Nat) : ByteArray := Id.run do
  let x := f.extract (64 * a) (64 * a + 64)
  let y := f.extract (64 * b) (64 * b + 64)
  let mut out := f
  for q in [0:4] do
    out := put32 out (64 * d + 16 * q) (le32 x (16 * q + 8))
    out := put32 out (64 * d + 16 * q + 4) (le32 y (16 * q + 8))
    out := put32 out (64 * d + 16 * q + 8) (le32 x (16 * q + 12))
    out := put32 out (64 * d + 16 * q + 12) (le32 y (16 * q + 12))
  return out

/-- In each quarter (two 64-bit numbers): the first of `a`, then the first of `b`. -/
def unpackLow64 (f : ByteArray) (d a b : Nat) : ByteArray := Id.run do
  let x := f.extract (64 * a) (64 * a + 64)
  let y := f.extract (64 * b) (64 * b + 64)
  let mut out := f
  for q in [0:4] do
    out := put64 out (64 * d + 16 * q) (le64 x (16 * q))
    out := put64 out (64 * d + 16 * q + 8) (le64 y (16 * q))
  return out

def unpackHigh64 (f : ByteArray) (d a b : Nat) : ByteArray := Id.run do
  let x := f.extract (64 * a) (64 * a + 64)
  let y := f.extract (64 * b) (64 * b + 64)
  let mut out := f
  for q in [0:4] do
    out := put64 out (64 * d + 16 * q) (le64 x (16 * q + 8))
    out := put64 out (64 * d + 16 * q + 8) (le64 y (16 * q + 8))
  return out

/-- Four quarters picked by `sel`, two bits each: the first two from `a`, the last two from `b`. -/
def shuffle128 (f : ByteArray) (d a b sel : Nat) : ByteArray := Id.run do
  let x := f.extract (64 * a) (64 * a + 64)
  let y := f.extract (64 * b) (64 * b + 64)
  let mut out := f
  out := x.copySlice (16 * (sel % 4)) out (64 * d) 16
  out := x.copySlice (16 * (sel / 4 % 4)) out (64 * d + 16) 16
  out := y.copySlice (16 * (sel / 16 % 4)) out (64 * d + 32) 16
  out := y.copySlice (16 * (sel / 64 % 4)) out (64 * d + 48) 16
  return out

/-- The quarter-round of BLAKE2s and BLAKE3 on registers `a`, `b`, `c`, `d`, with the message registers
`mx` and `my`: eight steps of add, exclusive-or and rotate. -/
def quarter32 (f : ByteArray) (a b c d mx my : Nat) : ByteArray :=
  let f := add32x3 f a a b mx
  let f := xorRor32 f d d a 16
  let f := add32 f c c d
  let f := xorRor32 f b b c 12
  let f := add32x3 f a a b my
  let f := xorRor32 f d d a 8
  let f := add32 f c c d
  xorRor32 f b b c 7

end Ref

/-- SHA-256's compression function over whole blocks (see `Ref.sha256Blocks`); with `sha`, the
processor's own instructions for it. -/
def sha256Blocks (state : ByteArray) (data : ByteArray) (off blocks : Nat) : ByteArray :=
  Ref.sha256Blocks state data off blocks

-- ---------------------------------------- the vector operations, as `leanc` compiles them

/-! The registers live in a `Vector UInt8 n`: n bytes, the length in the type, so that a register's
place is proven inside it by its number alone. Each operation asks for that proof (`by omega` finds it
for registers written as numbers): it is exactly the bound `leanc`'s instruction would otherwise check
at run time. -/

/-- The bytes of a vector of bytes, and back (with a proof of the length). -/
def bytes {n : Nat} (v : Vector UInt8 n) : ByteArray := ⟨v.toArray⟩
def lanesOf {n : Nat} (b : ByteArray) (h : b.size = n) : Vector UInt8 n := ⟨b.data, h⟩

/-- `b` as `n` bytes, if it has `n` (which the operations below always give back); otherwise `f`. -/
def keep {n : Nat} (b : ByteArray) (f : Vector UInt8 n) : Vector UInt8 n :=
  if h : b.size = f.size then lanesOf b h else f

/-- Register `d` := register `a` + register `b`, as sixteen 32-bit numbers. -/
def add32 {n : Nat} (f : Vector UInt8 n) (d a b : Nat) (_h : 64 * max d (max a b) + 64 ≤ n := by omega) : Vector UInt8 n := keep (Ref.add32 (bytes f) d a b) f
def xor {n : Nat} (f : Vector UInt8 n) (d a b : Nat) (_h : 64 * max d (max a b) + 64 ≤ n := by omega) : Vector UInt8 n := keep (Ref.xor (bytes f) d a b) f
def and {n : Nat} (f : Vector UInt8 n) (d a b : Nat) (_h : 64 * max d (max a b) + 64 ≤ n := by omega) : Vector UInt8 n := keep (Ref.and (bytes f) d a b) f
def ror32 {n : Nat} (f : Vector UInt8 n) (d a k : Nat) (_h : 64 * max d a + 64 ≤ n := by omega) : Vector UInt8 n := keep (Ref.ror32 (bytes f) d a k) f
/-- As thirty-two 16-bit numbers. -/
def add16 {n : Nat} (f : Vector UInt8 n) (d a b : Nat) (_h : 64 * max d (max a b) + 64 ≤ n := by omega) : Vector UInt8 n := keep (Ref.add16 (bytes f) d a b) f
def sub16 {n : Nat} (f : Vector UInt8 n) (d a b : Nat) (_h : 64 * max d (max a b) + 64 ≤ n := by omega) : Vector UInt8 n := keep (Ref.sub16 (bytes f) d a b) f
/-- As eight 64-bit numbers. -/
def add64 {n : Nat} (f : Vector UInt8 n) (d a b : Nat) (_h : 64 * max d (max a b) + 64 ≤ n := by omega) : Vector UInt8 n := keep (Ref.add64 (bytes f) d a b) f
def srl64 {n : Nat} (f : Vector UInt8 n) (d a k : Nat) (_h : 64 * max d a + 64 ≤ n := by omega) : Vector UInt8 n := keep (Ref.srl64 (bytes f) d a k) f
def sll64 {n : Nat} (f : Vector UInt8 n) (d a k : Nat) (_h : 64 * max d a + 64 ≤ n := by omega) : Vector UInt8 n := keep (Ref.sll64 (bytes f) d a k) f
def madd52lo {n : Nat} (f : Vector UInt8 n) (d acc a b : Nat) (_h : 64 * max (max d acc) (max a b) + 64 ≤ n := by omega) : Vector UInt8 n := keep (Ref.madd52lo (bytes f) d acc a b) f
def madd52hi {n : Nat} (f : Vector UInt8 n) (d acc a b : Nat) (_h : 64 * max (max d acc) (max a b) + 64 ≤ n := by omega) : Vector UInt8 n := keep (Ref.madd52hi (bytes f) d acc a b) f
def move {n : Nat} (f : Vector UInt8 n) (d a : Nat) (_h : 64 * max d a + 64 ≤ n := by omega) : Vector UInt8 n := keep (Ref.move (bytes f) d a) f
def set32 {n : Nat} (f : Vector UInt8 n) (d : Nat) (x : UInt64) (_h : 64 * d + 64 ≤ n := by omega) : Vector UInt8 n := keep (Ref.set32 (bytes f) d x) f
def add32x3 {n : Nat} (f : Vector UInt8 n) (d a b c : Nat) (_h : 64 * max (max d a) (max b c) + 64 ≤ n := by omega) : Vector UInt8 n := keep (Ref.add32x3 (bytes f) d a b c) f
def xorRor32 {n : Nat} (f : Vector UInt8 n) (d a b k : Nat) (_h : 64 * max d (max a b) + 64 ≤ n := by omega) : Vector UInt8 n := keep (Ref.xorRor32 (bytes f) d a b k) f
def unpackLow32 {n : Nat} (f : Vector UInt8 n) (d a b : Nat) (_h : 64 * max d (max a b) + 64 ≤ n := by omega) : Vector UInt8 n := keep (Ref.unpackLow32 (bytes f) d a b) f
def unpackHigh32 {n : Nat} (f : Vector UInt8 n) (d a b : Nat) (_h : 64 * max d (max a b) + 64 ≤ n := by omega) : Vector UInt8 n := keep (Ref.unpackHigh32 (bytes f) d a b) f
def unpackLow64 {n : Nat} (f : Vector UInt8 n) (d a b : Nat) (_h : 64 * max d (max a b) + 64 ≤ n := by omega) : Vector UInt8 n := keep (Ref.unpackLow64 (bytes f) d a b) f
def unpackHigh64 {n : Nat} (f : Vector UInt8 n) (d a b : Nat) (_h : 64 * max d (max a b) + 64 ≤ n := by omega) : Vector UInt8 n := keep (Ref.unpackHigh64 (bytes f) d a b) f
def shuffle128 {n : Nat} (f : Vector UInt8 n) (d a b sel : Nat) (_h : 64 * max d (max a b) + 64 ≤ n := by omega) : Vector UInt8 n := keep (Ref.shuffle128 (bytes f) d a b sel) f
/-- (The four registers must be different ones.) -/
def quarter32 {n : Nat} (f : Vector UInt8 n) (a b c d mx my : Nat) (_h : 64 * max (max (max a b) (max c d)) (max mx my) + 64 ≤ n := by omega) : Vector UInt8 n := keep (Ref.quarter32 (bytes f) a b c d mx my) f

/-- `copySlice` into the middle of an array leaves it as long as it was. -/
theorem copySlice_size (src dest : ByteArray) (so d len : Nat) (h : d + len ≤ dest.size) :
    (src.copySlice so dest d len).size = dest.size := by
  simp only [ByteArray.copySlice, ByteArray.size, Array.size_append, Array.size_extract]
  simp only [ByteArray.size] at h
  omega

/-- Register `d` := 64 bytes of `src` from `off` (as many as there are). -/
def load {n : Nat} (f : Vector UInt8 n) (d : Nat) (src : ByteArray) (off : Nat) (h : 64 * d + 64 ≤ n := by omega) : Vector UInt8 n :=
  lanesOf (src.copySlice off (bytes f) (64 * d) 64) (by rw [copySlice_size] <;> simp only [bytes, ByteArray.size, Vector.size_toArray] <;> omega)

/-- The low four bytes of `v` at `o`. -/
def lane32 {n : Nat} (f : Vector UInt8 n) (o : Nat) (v : UInt64) (_h : o + 4 ≤ n := by omega) : Vector UInt8 n :=
  (((f.set o v.toUInt8).set (o + 1) (v >>> 8).toUInt8).set (o + 2) (v >>> 16).toUInt8).set (o + 3) (v >>> 24).toUInt8

-- ------------------------------------------------ arithmetic modulo a number of six words

/-! Numbers of six 64-bit words, least significant first, modulo `m` (odd, below 2³⁸⁴), as BLS12-381 keeps
them (lib/Crypto/Bls12381.lean). `leanc` puts a few hundred bytes of machine code in the place of each of the
three, with what they give made the same for every input, those the Lean lets wrap around included
(leanc/code/field6.py writes its source). A carry out of an addition is seen by the sum being smaller than what
was added, a borrow by the difference being larger. -/

namespace Ref

/-- The words `r`, less `m` if they are at least `m`. -/
@[inline] def reduceOnce6 (r0 r1 r2 r3 r4 r5 : UInt64) (m : Vector UInt64 6) : Vector UInt64 6 :=
  let m0 := m[0]'(by omega)
  let m1 := m[1]'(by omega)
  let m2 := m[2]'(by omega)
  let m3 := m[3]'(by omega)
  let m4 := m[4]'(by omega)
  let m5 := m[5]'(by omega)
  let w0 := bit (r0 < m0)
  let e1 := r1 - m1
  let w1 := bit (r1 < m1) ||| bit (e1 < w0)
  let e2 := r2 - m2
  let w2 := bit (r2 < m2) ||| bit (e2 < w1)
  let e3 := r3 - m3
  let w3 := bit (r3 < m3) ||| bit (e3 < w2)
  let e4 := r4 - m4
  let w4 := bit (r4 < m4) ||| bit (e4 < w3)
  let e5 := r5 - m5
  let w5 := bit (r5 < m5) ||| bit (e5 < w4)
  if w5 == 0 then #v[r0 - m0, e1 - w0, e2 - w1, e3 - w2, e4 - w3, e5 - w4]
  else #v[r0, r1, r2, r3, r4, r5]

/-- See `Fast.mulMont6`. -/
def mulMont6 (x y m : Vector UInt64 6) (inv : UInt64) : Vector UInt64 6 := Id.run do
  let x0 := x[0]'(by omega)
  let x1 := x[1]'(by omega)
  let x2 := x[2]'(by omega)
  let x3 := x[3]'(by omega)
  let x4 := x[4]'(by omega)
  let x5 := x[5]'(by omega)
  let m0 := m[0]'(by omega)
  let m1 := m[1]'(by omega)
  let m2 := m[2]'(by omega)
  let m3 := m[3]'(by omega)
  let m4 := m[4]'(by omega)
  let m5 := m[5]'(by omega)
  let mut t0 : UInt64 := 0
  let mut t1 : UInt64 := 0
  let mut t2 : UInt64 := 0
  let mut t3 : UInt64 := 0
  let mut t4 : UInt64 := 0
  let mut t5 : UInt64 := 0
  for h : i in [0:6] do
    have : i < 6 := h.upper
    let b := y[i]
    -- add `x` times this word of `y`
    let l0 := x0 * b
    let s0 := t0 + l0
    let c0 := mulHi x0 b + bit (s0 < l0)
    let l1 := x1 * b
    let u1 := t1 + l1
    let s1 := u1 + c0
    let c1 := mulHi x1 b + bit (u1 < l1) + bit (s1 < c0)
    let l2 := x2 * b
    let u2 := t2 + l2
    let s2 := u2 + c1
    let c2 := mulHi x2 b + bit (u2 < l2) + bit (s2 < c1)
    let l3 := x3 * b
    let u3 := t3 + l3
    let s3 := u3 + c2
    let c3 := mulHi x3 b + bit (u3 < l3) + bit (s3 < c2)
    let l4 := x4 * b
    let u4 := t4 + l4
    let s4 := u4 + c3
    let c4 := mulHi x4 b + bit (u4 < l4) + bit (s4 < c3)
    let l5 := x5 * b
    let u5 := t5 + l5
    let s5 := u5 + c4
    let c5 := mulHi x5 b + bit (u5 < l5) + bit (s5 < c4)
    -- add the multiple of `m` that makes the lowest word zero, and drop that word
    let q := s0 * inv
    let n0 := q * m0
    let d0 := mulHi q m0 + bit (s0 + n0 < n0)
    let n1 := q * m1
    let v1 := s1 + n1
    let r1 := v1 + d0
    let d1 := mulHi q m1 + bit (v1 < n1) + bit (r1 < d0)
    let n2 := q * m2
    let v2 := s2 + n2
    let r2 := v2 + d1
    let d2 := mulHi q m2 + bit (v2 < n2) + bit (r2 < d1)
    let n3 := q * m3
    let v3 := s3 + n3
    let r3 := v3 + d2
    let d3 := mulHi q m3 + bit (v3 < n3) + bit (r3 < d2)
    let n4 := q * m4
    let v4 := s4 + n4
    let r4 := v4 + d3
    let d4 := mulHi q m4 + bit (v4 < n4) + bit (r4 < d3)
    let n5 := q * m5
    let v5 := s5 + n5
    let r5 := v5 + d4
    let d5 := mulHi q m5 + bit (v5 < n5) + bit (r5 < d4)
    t0 := r1
    t1 := r2
    t2 := r3
    t3 := r4
    t4 := r5
    t5 := c5 + d5
  return reduceOnce6 t0 t1 t2 t3 t4 t5 m

/-- See `Fast.addMod6`. -/
def addMod6 (a b m : Vector UInt64 6) : Vector UInt64 6 :=
  let a0 := a[0]'(by omega)
  let a1 := a[1]'(by omega)
  let a2 := a[2]'(by omega)
  let a3 := a[3]'(by omega)
  let a4 := a[4]'(by omega)
  let a5 := a[5]'(by omega)
  let s0 := a0 + b[0]'(by omega)
  let c0 := bit (s0 < a0)
  let t1 := a1 + b[1]'(by omega)
  let s1 := t1 + c0
  let c1 := bit (t1 < a1) ||| bit (s1 < t1)
  let t2 := a2 + b[2]'(by omega)
  let s2 := t2 + c1
  let c2 := bit (t2 < a2) ||| bit (s2 < t2)
  let t3 := a3 + b[3]'(by omega)
  let s3 := t3 + c2
  let c3 := bit (t3 < a3) ||| bit (s3 < t3)
  let t4 := a4 + b[4]'(by omega)
  let s4 := t4 + c3
  let c4 := bit (t4 < a4) ||| bit (s4 < t4)
  reduceOnce6 s0 s1 s2 s3 s4 (a5 + b[5]'(by omega) + c4) m

/-- See `Fast.subMod6`. -/
def subMod6 (a b m : Vector UInt64 6) : Vector UInt64 6 :=
  let a0 := a[0]'(by omega)
  let a1 := a[1]'(by omega)
  let a2 := a[2]'(by omega)
  let a3 := a[3]'(by omega)
  let a4 := a[4]'(by omega)
  let a5 := a[5]'(by omega)
  let b0 := b[0]'(by omega)
  let b1 := b[1]'(by omega)
  let b2 := b[2]'(by omega)
  let b3 := b[3]'(by omega)
  let b4 := b[4]'(by omega)
  let b5 := b[5]'(by omega)
  let w0 := bit (a0 < b0)
  let e1 := a1 - b1
  let w1 := bit (a1 < b1) ||| bit (e1 < w0)
  let e2 := a2 - b2
  let w2 := bit (a2 < b2) ||| bit (e2 < w1)
  let e3 := a3 - b3
  let w3 := bit (a3 < b3) ||| bit (e3 < w2)
  let e4 := a4 - b4
  let w4 := bit (a4 < b4) ||| bit (e4 < w3)
  let e5 := a5 - b5
  let w5 := bit (a5 < b5) ||| bit (e5 < w4)
  let d0 := a0 - b0
  let d1 := e1 - w0
  let d2 := e2 - w1
  let d3 := e3 - w2
  let d4 := e4 - w3
  let d5 := e5 - w4
  if w5 == 0 then #v[d0, d1, d2, d3, d4, d5]
  else
    -- (a borrow out of the top word: `m` added back, the carry out of the top dropped)
    let s0 := d0 + m[0]'(by omega)
    let c0 := bit (s0 < d0)
    let t1 := d1 + m[1]'(by omega)
    let s1 := t1 + c0
    let c1 := bit (t1 < d1) ||| bit (s1 < t1)
    let t2 := d2 + m[2]'(by omega)
    let s2 := t2 + c1
    let c2 := bit (t2 < d2) ||| bit (s2 < t2)
    let t3 := d3 + m[3]'(by omega)
    let s3 := t3 + c2
    let c3 := bit (t3 < d3) ||| bit (s3 < t3)
    let t4 := d4 + m[4]'(by omega)
    let s4 := t4 + c3
    let c4 := bit (t4 < d4) ||| bit (s4 < t4)
    #v[s0, s1, s2, s3, s4, d5 + m[5]'(by omega) + c4]

end Ref

/-- The Montgomery product `x × y / 2³⁸⁴` modulo `m`, for `inv` = −m⁻¹ modulo 2⁶⁴: one round per word of `y`
(it adds `x` times the word, then the multiple of `m` that makes the lowest word zero, and drops that word),
then `m` taken off once if what is left is at least `m`. For `x` and `y` below `m`, the result is below `m`.
`leanc`'s machine code for it needs `adx`; code asks that first and takes `Ref.mulMont6` otherwise. -/
def mulMont6 (x y m : Vector UInt64 6) (inv : UInt64) : Vector UInt64 6 := Ref.mulMont6 x y m inv

/-- `a + b` (the carry out of the top word dropped), less `m` if that is at least `m`. -/
def addMod6 (a b m : Vector UInt64 6) : Vector UInt64 6 := Ref.addMod6 a b m

/-- `a − b`, plus `m` if that goes below zero (the carry out of the top word dropped). -/
def subMod6 (a b m : Vector UInt64 6) : Vector UInt64 6 := Ref.subMod6 a b m

end Fast
