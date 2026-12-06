import Fast

/-!
# BLAKE3

Solana hashes every account with BLAKE3, and not to 32 bytes: to 2048, which
it reads as 1024 sixteen-bit numbers (see `Solana.LtHash`). So this module
gives both the ordinary hash and the *extendable output*.

The design, briefly. Input is cut into chunks of 1024 bytes; each chunk is
hashed block by block (64 bytes) with one compression function; the chunks'
values are then combined pairwise into a binary tree. The last compression,
at the root, can be repeated with a counter to give as much output as is
wanted.
-/

namespace Blake3

/-- A chaining value: the eight words that one compression hands on to the next. -/
structure Cv where
  w0 : UInt32
  w1 : UInt32
  w2 : UInt32
  w3 : UInt32
  w4 : UInt32
  w5 : UInt32
  w6 : UInt32
  w7 : UInt32
  deriving Inhabited

def iv : Cv := ⟨0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19⟩

def chunkStart : UInt32 := 1
def chunkEnd : UInt32 := 2
def parent : UInt32 := 4
def root : UInt32 := 8

@[inline] def rotr (x : UInt32) (n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

/-- The compression function. `cv` is the chaining value, the block is the 64 bytes of `b` at `off`
(zeros for what lies past the end), `counter` the chunk number or the output block number.
Returns all 16 words of output; the first 8 are the new chaining value. -/
def compress (cv : Cv) (b : ByteArray) (off : Nat) (counter : UInt64) (blockLen flags : UInt32) : Vector UInt32 16 := Id.run do
  let mut m0 := (Fast.le32 b off).toUInt32
  let mut m1 := (Fast.le32 b (off + 4)).toUInt32
  let mut m2 := (Fast.le32 b (off + 8)).toUInt32
  let mut m3 := (Fast.le32 b (off + 12)).toUInt32
  let mut m4 := (Fast.le32 b (off + 16)).toUInt32
  let mut m5 := (Fast.le32 b (off + 20)).toUInt32
  let mut m6 := (Fast.le32 b (off + 24)).toUInt32
  let mut m7 := (Fast.le32 b (off + 28)).toUInt32
  let mut m8 := (Fast.le32 b (off + 32)).toUInt32
  let mut m9 := (Fast.le32 b (off + 36)).toUInt32
  let mut m10 := (Fast.le32 b (off + 40)).toUInt32
  let mut m11 := (Fast.le32 b (off + 44)).toUInt32
  let mut m12 := (Fast.le32 b (off + 48)).toUInt32
  let mut m13 := (Fast.le32 b (off + 52)).toUInt32
  let mut m14 := (Fast.le32 b (off + 56)).toUInt32
  let mut m15 := (Fast.le32 b (off + 60)).toUInt32
  let mut v0 := cv.w0
  let mut v1 := cv.w1
  let mut v2 := cv.w2
  let mut v3 := cv.w3
  let mut v4 := cv.w4
  let mut v5 := cv.w5
  let mut v6 := cv.w6
  let mut v7 := cv.w7
  let mut v8 := iv.w0
  let mut v9 := iv.w1
  let mut v10 := iv.w2
  let mut v11 := iv.w3
  let mut v12 := counter.toUInt32
  let mut v13 := (counter >>> 32).toUInt32
  let mut v14 := blockLen
  let mut v15 := flags
  for _ in [0:7] do
    v0 := v0 + v4 + m0
    v12 := rotr (v12 ^^^ v0) 16
    v8 := v8 + v12
    v4 := rotr (v4 ^^^ v8) 12
    v0 := v0 + v4 + m1
    v12 := rotr (v12 ^^^ v0) 8
    v8 := v8 + v12
    v4 := rotr (v4 ^^^ v8) 7
    v1 := v1 + v5 + m2
    v13 := rotr (v13 ^^^ v1) 16
    v9 := v9 + v13
    v5 := rotr (v5 ^^^ v9) 12
    v1 := v1 + v5 + m3
    v13 := rotr (v13 ^^^ v1) 8
    v9 := v9 + v13
    v5 := rotr (v5 ^^^ v9) 7
    v2 := v2 + v6 + m4
    v14 := rotr (v14 ^^^ v2) 16
    v10 := v10 + v14
    v6 := rotr (v6 ^^^ v10) 12
    v2 := v2 + v6 + m5
    v14 := rotr (v14 ^^^ v2) 8
    v10 := v10 + v14
    v6 := rotr (v6 ^^^ v10) 7
    v3 := v3 + v7 + m6
    v15 := rotr (v15 ^^^ v3) 16
    v11 := v11 + v15
    v7 := rotr (v7 ^^^ v11) 12
    v3 := v3 + v7 + m7
    v15 := rotr (v15 ^^^ v3) 8
    v11 := v11 + v15
    v7 := rotr (v7 ^^^ v11) 7
    v0 := v0 + v5 + m8
    v15 := rotr (v15 ^^^ v0) 16
    v10 := v10 + v15
    v5 := rotr (v5 ^^^ v10) 12
    v0 := v0 + v5 + m9
    v15 := rotr (v15 ^^^ v0) 8
    v10 := v10 + v15
    v5 := rotr (v5 ^^^ v10) 7
    v1 := v1 + v6 + m10
    v12 := rotr (v12 ^^^ v1) 16
    v11 := v11 + v12
    v6 := rotr (v6 ^^^ v11) 12
    v1 := v1 + v6 + m11
    v12 := rotr (v12 ^^^ v1) 8
    v11 := v11 + v12
    v6 := rotr (v6 ^^^ v11) 7
    v2 := v2 + v7 + m12
    v13 := rotr (v13 ^^^ v2) 16
    v8 := v8 + v13
    v7 := rotr (v7 ^^^ v8) 12
    v2 := v2 + v7 + m13
    v13 := rotr (v13 ^^^ v2) 8
    v8 := v8 + v13
    v7 := rotr (v7 ^^^ v8) 7
    v3 := v3 + v4 + m14
    v14 := rotr (v14 ^^^ v3) 16
    v9 := v9 + v14
    v4 := rotr (v4 ^^^ v9) 12
    v3 := v3 + v4 + m15
    v14 := rotr (v14 ^^^ v3) 8
    v9 := v9 + v14
    v4 := rotr (v4 ^^^ v9) 7
    -- the message words move for the next round: word i takes word [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8][i]
    let t0 := m0
    m0 := m2
    m2 := m3
    m3 := m10
    m10 := m12
    m12 := m9
    m9 := m11
    m11 := m5
    m5 := t0
    let t1 := m1
    m1 := m6
    m6 := m4
    m4 := m7
    m7 := m13
    m13 := m14
    m14 := m15
    m15 := m8
    m8 := t1
  return #v[v0 ^^^ v8, v1 ^^^ v9, v2 ^^^ v10, v3 ^^^ v11, v4 ^^^ v12, v5 ^^^ v13, v6 ^^^ v14, v7 ^^^ v15,
    v8 ^^^ cv.w0, v9 ^^^ cv.w1, v10 ^^^ cv.w2, v11 ^^^ cv.w3, v12 ^^^ cv.w4, v13 ^^^ cv.w5, v14 ^^^ cv.w6, v15 ^^^ cv.w7]

/-- The chaining value a compression leaves: the first eight words of its output. -/
def chain (cv : Cv) (b : ByteArray) (off : Nat) (counter : UInt64) (blockLen flags : UInt32) : Cv :=
  let w := compress cv b off counter blockLen flags
  ⟨w[0], w[1], w[2], w[3], w[4], w[5], w[6], w[7]⟩

/-- A compression that has not been done yet: the root's can be repeated for more output. `block` is
its block, 64 bytes or fewer (zeros are understood after them). -/
structure Node where
  cv : Cv
  block : ByteArray
  counter : UInt64
  blockLen : UInt32
  flags : UInt32
  deriving Inhabited

def Node.value (n : Node) : Cv := chain n.cv n.block 0 n.counter n.blockLen n.flags

/-- One chunk: the `length` bytes (at most 1024) of `b` at `start`, chunk number `counter`. -/
def chunk (b : ByteArray) (start length : Nat) (counter : UInt64) : Node := Id.run do
  let stop := start + length
  let mut cv := iv
  let mut flags := chunkStart
  let mut o := start
  -- every block but the last (the last may be full, partial, or empty)
  while o < stop - 64 do
    cv := chain cv b o counter 64 flags
    flags := 0
    o := o + 64
  return ⟨cv, b.extract o stop, counter, (stop - o).toUInt32, flags ||| chunkEnd⟩

/-- `b` with the eight words of `c` after it. -/
def Cv.after (c : Cv) (b : ByteArray) : ByteArray :=
  Fast.push32 (Fast.push32 (Fast.push32 (Fast.push32 (Fast.push32 (Fast.push32 (Fast.push32 (Fast.push32 b
    c.w0.toUInt64) c.w1.toUInt64) c.w2.toUInt64) c.w3.toUInt64) c.w4.toUInt64) c.w5.toUInt64) c.w6.toUInt64) c.w7.toUInt64

def join (left right : Cv) : Node :=
  ⟨iv, right.after (left.after (ByteArray.emptyWithCapacity 64)), 0, 64, parent⟩

/-- The values of the finished subtrees (largest first: one for each set bit of the number of chunks done)
with the `value` of chunk `number` added: subtrees of the same size are joined. -/
def grow (stack0 : Array Cv) (value0 : Cv) (number : Nat) : Array Cv := Id.run do
  let mut stack := stack0
  let mut value := value0
  let mut done := number + 1
  -- (the stack holds a value for every set bit of `done` below the lowest: it is asked, so that this is seen)
  while done % 2 == 0 do
    if h : 0 < stack.size then
      value := (join stack[stack.size - 1] value).value
      stack := stack.pop
      done := done / 2
    else
      break
  return stack.push value

/-- The root: the last chunk's node, joined with the subtrees before it. -/
def rootOf (stack : Array Cv) (last : Node) : Node := Id.run do
  let mut node := last
  for h : k in [0:stack.size] do
    have : k < stack.size := h.upper
    node := join stack[stack.size - 1 - k] node.value
  return node

-- ---------------------------------------------------------------- sixteen at once
--
-- With AVX-512 the compression function can be run on sixteen inputs at the price of one: each of its
-- sixteen state words becomes a register holding that word for all sixteen (see `Fast`). Two things
-- here have sixteen independent inputs: the chunks of a long input, and the output blocks of a root.
--
-- The registers of the file: 0-15 the state, 16-31 the message words, 32-39 the chaining value,
-- 40-55 sixteen blocks as they lie in memory (one per register), 56-71 scratch, 72 the numbers 0 to 15.
-- `Fast.quarter32` is the quarter-round on registers: the same eight steps as in `compress`.

namespace Wide

/-- The file: 80 registers of 64 bytes. -/
abbrev Regs := Vector UInt8 5120

def template : Regs := Id.run do
  let mut f : Regs := Vector.replicate 5120 0
  for h : i in [0:16] do
    have : i < 16 := h.upper
    f := f.set (64 * 72 + 4 * i) i.toUInt8
  return f

/-- The seven rounds, on the state in registers 0-15 with the message in 16-31. (Written out: the
registers an instruction uses are part of the instruction.) -/
def rounds (f0 : Regs) : Regs :=
  let f := Fast.quarter32 f0 0 4 8 12 16 17
  let f := Fast.quarter32 f 1 5 9 13 18 19
  let f := Fast.quarter32 f 2 6 10 14 20 21
  let f := Fast.quarter32 f 3 7 11 15 22 23
  let f := Fast.quarter32 f 0 5 10 15 24 25
  let f := Fast.quarter32 f 1 6 11 12 26 27
  let f := Fast.quarter32 f 2 7 8 13 28 29
  let f := Fast.quarter32 f 3 4 9 14 30 31
  let f := Fast.quarter32 f 0 4 8 12 18 22
  let f := Fast.quarter32 f 1 5 9 13 19 26
  let f := Fast.quarter32 f 2 6 10 14 23 16
  let f := Fast.quarter32 f 3 7 11 15 20 29
  let f := Fast.quarter32 f 0 5 10 15 17 27
  let f := Fast.quarter32 f 1 6 11 12 28 21
  let f := Fast.quarter32 f 2 7 8 13 25 30
  let f := Fast.quarter32 f 3 4 9 14 31 24
  let f := Fast.quarter32 f 0 4 8 12 19 20
  let f := Fast.quarter32 f 1 5 9 13 26 28
  let f := Fast.quarter32 f 2 6 10 14 29 18
  let f := Fast.quarter32 f 3 7 11 15 23 30
  let f := Fast.quarter32 f 0 5 10 15 22 21
  let f := Fast.quarter32 f 1 6 11 12 25 16
  let f := Fast.quarter32 f 2 7 8 13 27 31
  let f := Fast.quarter32 f 3 4 9 14 24 17
  let f := Fast.quarter32 f 0 4 8 12 26 23
  let f := Fast.quarter32 f 1 5 9 13 28 25
  let f := Fast.quarter32 f 2 6 10 14 30 19
  let f := Fast.quarter32 f 3 7 11 15 29 31
  let f := Fast.quarter32 f 0 5 10 15 20 16
  let f := Fast.quarter32 f 1 6 11 12 27 18
  let f := Fast.quarter32 f 2 7 8 13 21 24
  let f := Fast.quarter32 f 3 4 9 14 17 22
  let f := Fast.quarter32 f 0 4 8 12 28 29
  let f := Fast.quarter32 f 1 5 9 13 25 27
  let f := Fast.quarter32 f 2 6 10 14 31 26
  let f := Fast.quarter32 f 3 7 11 15 30 24
  let f := Fast.quarter32 f 0 5 10 15 23 18
  let f := Fast.quarter32 f 1 6 11 12 21 19
  let f := Fast.quarter32 f 2 7 8 13 16 17
  let f := Fast.quarter32 f 3 4 9 14 22 20
  let f := Fast.quarter32 f 0 4 8 12 25 30
  let f := Fast.quarter32 f 1 5 9 13 27 21
  let f := Fast.quarter32 f 2 6 10 14 24 28
  let f := Fast.quarter32 f 3 7 11 15 31 17
  let f := Fast.quarter32 f 0 5 10 15 29 19
  let f := Fast.quarter32 f 1 6 11 12 16 26
  let f := Fast.quarter32 f 2 7 8 13 18 22
  let f := Fast.quarter32 f 3 4 9 14 20 23
  let f := Fast.quarter32 f 0 4 8 12 27 31
  let f := Fast.quarter32 f 1 5 9 13 21 16
  let f := Fast.quarter32 f 2 6 10 14 17 25
  let f := Fast.quarter32 f 3 7 11 15 24 22
  let f := Fast.quarter32 f 0 5 10 15 30 26
  let f := Fast.quarter32 f 1 6 11 12 18 28
  let f := Fast.quarter32 f 2 7 8 13 19 20
  let f := Fast.quarter32 f 3 4 9 14 23 29
  f

/-- Sixteen registers of sixteen numbers, turned: what was number `j` of register `40 + i` becomes number
`i` of register `16 + j`. Registers 40-71 are used up. -/
def transpose (f0 : Regs) : Regs :=
  let f := Fast.unpackLow32 f0 56 40 41
  let f := Fast.unpackHigh32 f 57 40 41
  let f := Fast.unpackLow32 f 58 42 43
  let f := Fast.unpackHigh32 f 59 42 43
  let f := Fast.unpackLow32 f 60 44 45
  let f := Fast.unpackHigh32 f 61 44 45
  let f := Fast.unpackLow32 f 62 46 47
  let f := Fast.unpackHigh32 f 63 46 47
  let f := Fast.unpackLow32 f 64 48 49
  let f := Fast.unpackHigh32 f 65 48 49
  let f := Fast.unpackLow32 f 66 50 51
  let f := Fast.unpackHigh32 f 67 50 51
  let f := Fast.unpackLow32 f 68 52 53
  let f := Fast.unpackHigh32 f 69 52 53
  let f := Fast.unpackLow32 f 70 54 55
  let f := Fast.unpackHigh32 f 71 54 55
  let f := Fast.unpackLow64 f 40 56 58
  let f := Fast.unpackHigh64 f 41 56 58
  let f := Fast.unpackLow64 f 42 57 59
  let f := Fast.unpackHigh64 f 43 57 59
  let f := Fast.unpackLow64 f 44 60 62
  let f := Fast.unpackHigh64 f 45 60 62
  let f := Fast.unpackLow64 f 46 61 63
  let f := Fast.unpackHigh64 f 47 61 63
  let f := Fast.unpackLow64 f 48 64 66
  let f := Fast.unpackHigh64 f 49 64 66
  let f := Fast.unpackLow64 f 50 65 67
  let f := Fast.unpackHigh64 f 51 65 67
  let f := Fast.unpackLow64 f 52 68 70
  let f := Fast.unpackHigh64 f 53 68 70
  let f := Fast.unpackLow64 f 54 69 71
  let f := Fast.unpackHigh64 f 55 69 71
  let f := Fast.shuffle128 f 56 40 44 0x88
  let f := Fast.shuffle128 f 60 40 44 0xDD
  let f := Fast.shuffle128 f 57 41 45 0x88
  let f := Fast.shuffle128 f 61 41 45 0xDD
  let f := Fast.shuffle128 f 58 42 46 0x88
  let f := Fast.shuffle128 f 62 42 46 0xDD
  let f := Fast.shuffle128 f 59 43 47 0x88
  let f := Fast.shuffle128 f 63 43 47 0xDD
  let f := Fast.shuffle128 f 64 48 52 0x88
  let f := Fast.shuffle128 f 68 48 52 0xDD
  let f := Fast.shuffle128 f 65 49 53 0x88
  let f := Fast.shuffle128 f 69 49 53 0xDD
  let f := Fast.shuffle128 f 66 50 54 0x88
  let f := Fast.shuffle128 f 70 50 54 0xDD
  let f := Fast.shuffle128 f 67 51 55 0x88
  let f := Fast.shuffle128 f 71 51 55 0xDD
  let f := Fast.shuffle128 f 16 56 64 0x88
  let f := Fast.shuffle128 f 24 56 64 0xDD
  let f := Fast.shuffle128 f 17 57 65 0x88
  let f := Fast.shuffle128 f 25 57 65 0xDD
  let f := Fast.shuffle128 f 18 58 66 0x88
  let f := Fast.shuffle128 f 26 58 66 0xDD
  let f := Fast.shuffle128 f 19 59 67 0x88
  let f := Fast.shuffle128 f 27 59 67 0xDD
  let f := Fast.shuffle128 f 20 60 68 0x88
  let f := Fast.shuffle128 f 28 60 68 0xDD
  let f := Fast.shuffle128 f 21 61 69 0x88
  let f := Fast.shuffle128 f 29 61 69 0xDD
  let f := Fast.shuffle128 f 22 62 70 0x88
  let f := Fast.shuffle128 f 30 62 70 0xDD
  let f := Fast.shuffle128 f 23 63 71 0x88
  let f := Fast.shuffle128 f 31 63 71 0xDD
  f

/-- Output blocks `base` to `base + 15` of a root node: afterwards registers 16-31 hold them, 64 bytes
each, in order (bytes 1024 to 2047 of the file). -/
def output (f0 : Regs) (n : Node) (base : UInt64) : Regs := Id.run do
  let mut f := f0
  f := Fast.set32 f 0 n.cv.w0.toUInt64
  f := Fast.set32 f 1 n.cv.w1.toUInt64
  f := Fast.set32 f 2 n.cv.w2.toUInt64
  f := Fast.set32 f 3 n.cv.w3.toUInt64
  f := Fast.set32 f 4 n.cv.w4.toUInt64
  f := Fast.set32 f 5 n.cv.w5.toUInt64
  f := Fast.set32 f 6 n.cv.w6.toUInt64
  f := Fast.set32 f 7 n.cv.w7.toUInt64
  f := Fast.move f 32 0
  f := Fast.move f 33 1
  f := Fast.move f 34 2
  f := Fast.move f 35 3
  f := Fast.move f 36 4
  f := Fast.move f 37 5
  f := Fast.move f 38 6
  f := Fast.move f 39 7
  f := Fast.set32 f 8 iv.w0.toUInt64
  f := Fast.set32 f 9 iv.w1.toUInt64
  f := Fast.set32 f 10 iv.w2.toUInt64
  f := Fast.set32 f 11 iv.w3.toUInt64
  -- the block number: `base` plus 0 to 15
  f := Fast.set32 f 12 base
  f := Fast.add32 f 12 12 72
  f := Fast.set32 f 13 (base >>> 32)
  f := Fast.set32 f 14 n.blockLen.toUInt64
  f := Fast.set32 f 15 (n.flags ||| root).toUInt64
  f := Fast.set32 f 16 (Fast.le32 n.block 0)
  f := Fast.set32 f 17 (Fast.le32 n.block 4)
  f := Fast.set32 f 18 (Fast.le32 n.block 8)
  f := Fast.set32 f 19 (Fast.le32 n.block 12)
  f := Fast.set32 f 20 (Fast.le32 n.block 16)
  f := Fast.set32 f 21 (Fast.le32 n.block 20)
  f := Fast.set32 f 22 (Fast.le32 n.block 24)
  f := Fast.set32 f 23 (Fast.le32 n.block 28)
  f := Fast.set32 f 24 (Fast.le32 n.block 32)
  f := Fast.set32 f 25 (Fast.le32 n.block 36)
  f := Fast.set32 f 26 (Fast.le32 n.block 40)
  f := Fast.set32 f 27 (Fast.le32 n.block 44)
  f := Fast.set32 f 28 (Fast.le32 n.block 48)
  f := Fast.set32 f 29 (Fast.le32 n.block 52)
  f := Fast.set32 f 30 (Fast.le32 n.block 56)
  f := Fast.set32 f 31 (Fast.le32 n.block 60)
  f := rounds f
  f := Fast.xor f 40 0 8
  f := Fast.xor f 41 1 9
  f := Fast.xor f 42 2 10
  f := Fast.xor f 43 3 11
  f := Fast.xor f 44 4 12
  f := Fast.xor f 45 5 13
  f := Fast.xor f 46 6 14
  f := Fast.xor f 47 7 15
  f := Fast.xor f 48 8 32
  f := Fast.xor f 49 9 33
  f := Fast.xor f 50 10 34
  f := Fast.xor f 51 11 35
  f := Fast.xor f 52 12 36
  f := Fast.xor f 53 13 37
  f := Fast.xor f 54 14 38
  f := Fast.xor f 55 15 39
  return transpose f

/-- A chunk to hash by `chunksOf`: the 1024 bytes of `data` at `off` (or fewer blocks' worth), which is
chunk number `off / 1024` of that input, the caller's input number `input`. -/
structure Piece where
  data : ByteArray
  off : Nat
  input : Nat
  deriving Inhabited

/-- Block `k` of up to sixteen chunks (of `pieces` from number `first` on, as many as there are), compressed
side by side: the chaining values in registers 32-39 are replaced by those after it. -/
def block (f0 : Regs) (pieces : Array Piece) (first k : Nat) : Regs := Id.run do
  let mut f := f0
  -- block `k` of every chunk, one to a register, then turned into sixteen registers of message words
  -- (a block that is not all there is left out: none is asked for), and every chunk's number, for
  -- registers 12 and 13
  for h : j in [0:min 16 (pieces.size - first)] do
    have : j < min 16 (pieces.size - first) := h.upper
    let p := pieces[first + j]
    if p.off + 64 * k + 64 <= p.data.size then
      f := Fast.load f (40 + j) p.data (p.off + 64 * k)
    let counter := (p.off / 1024).toUInt64
    f := Fast.lane32 f (64 * 12 + 4 * j) counter
    f := Fast.lane32 f (64 * 13 + 4 * j) (counter >>> 32)
  f := transpose f
  f := Fast.move f 0 32
  f := Fast.move f 1 33
  f := Fast.move f 2 34
  f := Fast.move f 3 35
  f := Fast.move f 4 36
  f := Fast.move f 5 37
  f := Fast.move f 6 38
  f := Fast.move f 7 39
  f := Fast.set32 f 8 iv.w0.toUInt64
  f := Fast.set32 f 9 iv.w1.toUInt64
  f := Fast.set32 f 10 iv.w2.toUInt64
  f := Fast.set32 f 11 iv.w3.toUInt64
  f := Fast.set32 f 14 64
  f := Fast.set32 f 15 ((if k == 0 then chunkStart else 0) ||| (if k == 15 then chunkEnd else 0)).toUInt64
  f := rounds f
  f := Fast.xor f 32 0 8
  f := Fast.xor f 33 1 9
  f := Fast.xor f 34 2 10
  f := Fast.xor f 35 3 11
  f := Fast.xor f 36 4 12
  f := Fast.xor f 37 5 13
  f := Fast.xor f 38 6 14
  f := Fast.xor f 39 7 15
  return f

/-- The first `blocks` blocks (1 to 16) of up to sixteen chunks, hashed side by side: of `pieces` from
number `first` on, as many as there are. With sixteen blocks the chunks are whole, and afterwards word
`i` of chunk `j`'s value is number `j` of register `32 + i`; with fewer, what is left there is the
chaining value before the blocks that were not done (the chunk's last). -/
def chunksOf (f0 : Regs) (pieces : Array Piece) (first blocks : Nat) : Regs := Id.run do
  let mut f := f0
  f := Fast.set32 f 32 iv.w0.toUInt64
  f := Fast.set32 f 33 iv.w1.toUInt64
  f := Fast.set32 f 34 iv.w2.toUInt64
  f := Fast.set32 f 35 iv.w3.toUInt64
  f := Fast.set32 f 36 iv.w4.toUInt64
  f := Fast.set32 f 37 iv.w5.toUInt64
  f := Fast.set32 f 38 iv.w6.toUInt64
  f := Fast.set32 f 39 iv.w7.toUInt64
  for k in [0:blocks] do
    f := block f pieces first k
  return f

/-- The value of chunk number `j` of those `chunks` hashed. -/
def value (r : Regs) (j : Nat) : Cv :=
  let f := Fast.bytes r
  ⟨(Fast.le32 f (64 * 32 + 4 * j)).toUInt32, (Fast.le32 f (64 * 33 + 4 * j)).toUInt32,
    (Fast.le32 f (64 * 34 + 4 * j)).toUInt32, (Fast.le32 f (64 * 35 + 4 * j)).toUInt32,
    (Fast.le32 f (64 * 36 + 4 * j)).toUInt32, (Fast.le32 f (64 * 37 + 4 * j)).toUInt32,
    (Fast.le32 f (64 * 38 + 4 * j)).toUInt32, (Fast.le32 f (64 * 39 + 4 * j)).toUInt32⟩

end Wide

/-- Hashes `b` down to the root of its tree. With `wide`, whole chunks are hashed sixteen at a time by
vector instructions; the result is the same either way. -/
def rootNodeBy (b : ByteArray) (wide : Bool) : Node := Id.run do
  -- the chunks before the last: every one of them whole
  let whole := (b.size - 1) / 1024
  let mut stack : Array Cv := Array.emptyWithCapacity 54
  let mut i := 0
  if wide && whole < 0xFFFFFFEF then
    -- two or more of them are done together
    let mut f := Wide.template
    while i < whole - 1 do
      let together := min 16 (whole - i)
      let mut pieces : Array Wide.Piece := Array.emptyWithCapacity 16
      for j in [0:together] do
        pieces := pieces.push ⟨b, (i + j) * 1024, 0⟩
      f := Wide.chunksOf f pieces 0 16
      for j in [0:together] do
        stack := grow stack (Wide.value f j) (i + j)
      i := i + together
  while i < whole do
    stack := grow stack (chunk b (i * 1024) 1024 i.toUInt64).value i
    i := i + 1
  return rootOf stack (chunk b (whole * 1024) (b.size - whole * 1024) whole.toUInt64)

def rootNode (b : ByteArray) : Node := rootNodeBy b Fast.quick

/-- The roots of several inputs, with the vector instructions: the chunks of all of them are hashed
sixteen at a time, whichever input each belongs to, and so are the leading blocks of their last chunks
(those of the same length together). The same roots as `rootNodeBy` gives one by one. -/
def rootNodesWide (inputs : Array ByteArray) : Array Node := Id.run do
  let mut f := Wide.template
  -- 1. every whole chunk (all of an input's chunks but its last) of every input
  let mut pieces : Array Wide.Piece := Array.emptyWithCapacity 64
  for h : n in [0:inputs.size] do
    have : n < inputs.size := h.upper
    let b := inputs[n]
    for c in [0:(b.size - 1) / 1024] do
      pieces := pieces.push ⟨b, c * 1024, n⟩
  let mut values : Array Cv := Array.emptyWithCapacity pieces.size
  let mut done := 0
  while done < pieces.size do
    let together := min 16 (pieces.size - done)
    f := Wide.chunksOf f pieces done 16
    for j in [0:together] do
      values := values.push (Wide.value f j)
    done := done + together
  -- 2. the last chunk of every input: its blocks but the last, those with the same number of them together
  let mut before : Vector Cv inputs.size := Vector.replicate inputs.size iv
  for blocks in [1:16] do
    let mut lasts : Array Wide.Piece := Array.emptyWithCapacity 16
    for h : n in [0:inputs.size] do
      have : n < inputs.size := h.upper
      let b := inputs[n]
      let start := (b.size - 1) / 1024 * 1024
      if (b.size - start - 1) / 64 == blocks then
        lasts := lasts.push ⟨b, start, n⟩
    let mut at_ := 0
    while at_ < lasts.size do
      let together := min 16 (lasts.size - at_)
      f := Wide.chunksOf f lasts at_ blocks
      for h : j in [0:together] do
        have : j < together := h.upper
        let n := lasts[at_ + j].input
        if h : n < inputs.size then
          before := before.set n (Wide.value f j)
      at_ := at_ + together
  -- 3. each input's tree, from its chunks' values
  let mut roots : Array Node := Array.emptyWithCapacity inputs.size
  let mut left := values.size -- values not yet taken
  for h : n in [0:inputs.size] do
    have : n < inputs.size := h.upper
    let b := inputs[n]
    let whole := (b.size - 1) / 1024
    let mut stack : Array Cv := Array.emptyWithCapacity 54
    for c in [0:whole] do
      -- (there is one for every whole chunk: it is asked, so that this is seen)
      let at_ := values.size - left + c
      if h : at_ < values.size then
        stack := grow stack values[at_] c
    left := left - whole
    let start := whole * 1024
    let led := (b.size - start - 1) / 64
    let o := start + 64 * led
    roots := roots.push (rootOf stack ⟨before[n], b.extract o b.size, whole.toUInt64,
      (b.size - o).toUInt32, (if led == 0 then chunkStart else 0) ||| chunkEnd⟩)
  return roots

/-- The roots of several inputs. -/
def rootNodes (inputs : Array ByteArray) (wide : Bool) : Array Node := Id.run do
  if wide then
    return rootNodesWide inputs
  let mut roots : Array Node := Array.emptyWithCapacity inputs.size
  for b in inputs do
    roots := roots.push (rootNodeBy b false)
  return roots

/-- The 16 words of output block number `k` of a root node. -/
@[inline] def Node.output (n : Node) (k : UInt64) : Vector UInt32 16 :=
  compress n.cv n.block 0 k n.blockLen (n.flags ||| root)

/-- `length` bytes of output. -/
def Node.bytes (n : Node) (length : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (length + 64)
  let mut k : UInt64 := 0
  while out.size < length do
    let words := n.output k
    for w in words do
      out := out.push w.toUInt8
      out := out.push (w >>> 8).toUInt8
      out := out.push (w >>> 16).toUInt8
      out := out.push (w >>> 24).toUInt8
    k := k + 1
  return out.extract 0 length

/-- `length` bytes of output; with `wide`, sixteen blocks at a time. -/
def Node.bytesBy (n : Node) (length : Nat) (wide : Bool) : ByteArray := Id.run do
  if !wide || length <= 64 then
    return n.bytes length
  let mut out := ByteArray.emptyWithCapacity (length + 1024)
  let mut f := Wide.template
  let mut k : UInt64 := 0
  while out.size < length do
    f := Wide.output f n k
    out := (Fast.bytes f).copySlice 1024 out out.size 1024
    k := k + 16
  -- (a whole number of 1024-byte rounds, as a lattice hash's 2048 are, is had already: no copy of it)
  return if out.size == length then out else out.extract 0 length

/-- `out` with `n.bytesBy length wide` after it, written there as they are made (no copy of them is made
first: the output of many roots, one after another, costs one copy of each). -/
def Node.bytesInto (n : Node) (out0 : ByteArray) (length : Nat) (wide : Bool) : ByteArray := Id.run do
  if !wide || length <= 64 then
    return out0 ++ n.bytes length
  let start := out0.size
  let mut out := out0
  let mut f := Wide.template
  let mut k : UInt64 := 0
  while out.size < start + length do
    f := Wide.output f n k
    out := (Fast.bytes f).copySlice 1024 out out.size (min 1024 (start + length - out.size))
    k := k + 16
  return out

/-- BLAKE3 of `b`: 32 bytes. -/
def hash (b : ByteArray) : ByteArray := (rootNode b).bytes 32

/-- BLAKE3 of `b`, extended to `length` bytes. -/
def xof (b : ByteArray) (length : Nat) : ByteArray := (rootNode b).bytesBy length Fast.quick

end Blake3
