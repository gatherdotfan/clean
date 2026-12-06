import Solana.Wire

/-!
# SipHash-1-3

A keyed hash of 64 bits: one round per eight bytes of input, three at the
end. The chain uses it, with a key of zero, to spread an epoch's stake
rewards over blocks (`Solana.Epoch`).
-/

namespace SipHash

@[inline] def rotl (x b : UInt64) : UInt64 := (x <<< b) ||| (x >>> (64 - b))

/-- The four words of state. -/
structure Sip where
  v0 : UInt64
  v1 : UInt64
  v2 : UInt64
  v3 : UInt64

/-- One round. -/
def round (v : Sip) : Sip :=
  let a := v.v0 + v.v1
  let b := rotl v.v1 13 ^^^ a
  let c := v.v2 + v.v3
  let d := rotl v.v3 16 ^^^ c
  let e := rotl a 32 + d
  let f := c + b
  ⟨e, rotl b 17 ^^^ f, rotl f 32, rotl d 21 ^^^ e⟩

def hash13 (k0 k1 : UInt64) (data : ByteArray) : UInt64 := Id.run do
  let mut v : Sip := ⟨k0 ^^^ 0x736f6d6570736575, k1 ^^^ 0x646f72616e646f6d, k0 ^^^ 0x6c7967656e657261, k1 ^^^ 0x7465646279746573⟩
  let whole := data.size / 8
  -- the last word: the bytes left over, and the length in its top byte
  let mut last := data.size.toUInt64 <<< 56
  for h : i in [8 * whole:data.size] do
    have : i < data.size := h.upper
    last := last ||| (data[i].toUInt64 <<< (8 * (i - 8 * whole)).toUInt64)
  for i in [0:whole + 1] do
    let m := if i == whole then last else Wire.u64 data (8 * i)
    v := round { v with v3 := v.v3 ^^^ m }
    v := { v with v0 := v.v0 ^^^ m }
  v := round (round (round { v with v2 := v.v2 ^^^ 0xff }))
  return v.v0 ^^^ v.v1 ^^^ v.v2 ^^^ v.v3

/-- `hash13 k0 k1 (a.extract ao (ao + 32) ++ b.extract bo (bo + 32))`, the 64 bytes read where they are, in
place, with no array made: as the chain hashes a stake address after a blockhash (`Epoch.partition`), a million
times at an epoch's start. The bytes must be there (`ao + 32 ≤ a.size`, `bo + 32 ≤ b.size`). -/
def hash13Of64 (k0 k1 : UInt64) (a : ByteArray) (ao : Nat) (b : ByteArray) (bo : Nat) : UInt64 :=
  -- (written out round by round, every word a value of its own: a loop would carry the state in an object
  -- made anew at each turn)
  let v0 := k0 ^^^ 0x736f6d6570736575
  let v1 := k1 ^^^ 0x646f72616e646f6d
  let v2 := k0 ^^^ 0x6c7967656e657261
  let v3 := k1 ^^^ 0x7465646279746573
  -- (word 0)
  let m := Wire.u64 a ao
  let v3 := v3 ^^^ m
  let a1 := v0 + v1
  let b1 := rotl v1 13 ^^^ a1
  let c1 := v2 + v3
  let d1 := rotl v3 16 ^^^ c1
  let e1 := rotl a1 32 + d1
  let f1 := c1 + b1
  let v0 := e1
  let v1 := rotl b1 17 ^^^ f1
  let v2 := rotl f1 32
  let v3 := rotl d1 21 ^^^ e1
  let v0 := v0 ^^^ m
  -- (word 1)
  let m := Wire.u64 a (ao + 8)
  let v3 := v3 ^^^ m
  let a1 := v0 + v1
  let b1 := rotl v1 13 ^^^ a1
  let c1 := v2 + v3
  let d1 := rotl v3 16 ^^^ c1
  let e1 := rotl a1 32 + d1
  let f1 := c1 + b1
  let v0 := e1
  let v1 := rotl b1 17 ^^^ f1
  let v2 := rotl f1 32
  let v3 := rotl d1 21 ^^^ e1
  let v0 := v0 ^^^ m
  -- (word 2)
  let m := Wire.u64 a (ao + 16)
  let v3 := v3 ^^^ m
  let a1 := v0 + v1
  let b1 := rotl v1 13 ^^^ a1
  let c1 := v2 + v3
  let d1 := rotl v3 16 ^^^ c1
  let e1 := rotl a1 32 + d1
  let f1 := c1 + b1
  let v0 := e1
  let v1 := rotl b1 17 ^^^ f1
  let v2 := rotl f1 32
  let v3 := rotl d1 21 ^^^ e1
  let v0 := v0 ^^^ m
  -- (word 3)
  let m := Wire.u64 a (ao + 24)
  let v3 := v3 ^^^ m
  let a1 := v0 + v1
  let b1 := rotl v1 13 ^^^ a1
  let c1 := v2 + v3
  let d1 := rotl v3 16 ^^^ c1
  let e1 := rotl a1 32 + d1
  let f1 := c1 + b1
  let v0 := e1
  let v1 := rotl b1 17 ^^^ f1
  let v2 := rotl f1 32
  let v3 := rotl d1 21 ^^^ e1
  let v0 := v0 ^^^ m
  -- (word 4)
  let m := Wire.u64 b bo
  let v3 := v3 ^^^ m
  let a1 := v0 + v1
  let b1 := rotl v1 13 ^^^ a1
  let c1 := v2 + v3
  let d1 := rotl v3 16 ^^^ c1
  let e1 := rotl a1 32 + d1
  let f1 := c1 + b1
  let v0 := e1
  let v1 := rotl b1 17 ^^^ f1
  let v2 := rotl f1 32
  let v3 := rotl d1 21 ^^^ e1
  let v0 := v0 ^^^ m
  -- (word 5)
  let m := Wire.u64 b (bo + 8)
  let v3 := v3 ^^^ m
  let a1 := v0 + v1
  let b1 := rotl v1 13 ^^^ a1
  let c1 := v2 + v3
  let d1 := rotl v3 16 ^^^ c1
  let e1 := rotl a1 32 + d1
  let f1 := c1 + b1
  let v0 := e1
  let v1 := rotl b1 17 ^^^ f1
  let v2 := rotl f1 32
  let v3 := rotl d1 21 ^^^ e1
  let v0 := v0 ^^^ m
  -- (word 6)
  let m := Wire.u64 b (bo + 16)
  let v3 := v3 ^^^ m
  let a1 := v0 + v1
  let b1 := rotl v1 13 ^^^ a1
  let c1 := v2 + v3
  let d1 := rotl v3 16 ^^^ c1
  let e1 := rotl a1 32 + d1
  let f1 := c1 + b1
  let v0 := e1
  let v1 := rotl b1 17 ^^^ f1
  let v2 := rotl f1 32
  let v3 := rotl d1 21 ^^^ e1
  let v0 := v0 ^^^ m
  -- (word 7)
  let m := Wire.u64 b (bo + 24)
  let v3 := v3 ^^^ m
  let a1 := v0 + v1
  let b1 := rotl v1 13 ^^^ a1
  let c1 := v2 + v3
  let d1 := rotl v3 16 ^^^ c1
  let e1 := rotl a1 32 + d1
  let f1 := c1 + b1
  let v0 := e1
  let v1 := rotl b1 17 ^^^ f1
  let v2 := rotl f1 32
  let v3 := rotl d1 21 ^^^ e1
  let v0 := v0 ^^^ m
  -- (the last word: no byte left over, the length (64) in its top byte)
  let m := 0x4000000000000000
  let v3 := v3 ^^^ m
  let a1 := v0 + v1
  let b1 := rotl v1 13 ^^^ a1
  let c1 := v2 + v3
  let d1 := rotl v3 16 ^^^ c1
  let e1 := rotl a1 32 + d1
  let f1 := c1 + b1
  let v0 := e1
  let v1 := rotl b1 17 ^^^ f1
  let v2 := rotl f1 32
  let v3 := rotl d1 21 ^^^ e1
  let v0 := v0 ^^^ m
  -- (then three rounds more)
  let v2 := v2 ^^^ 0xff
  let a1 := v0 + v1
  let b1 := rotl v1 13 ^^^ a1
  let c1 := v2 + v3
  let d1 := rotl v3 16 ^^^ c1
  let e1 := rotl a1 32 + d1
  let f1 := c1 + b1
  let v0 := e1
  let v1 := rotl b1 17 ^^^ f1
  let v2 := rotl f1 32
  let v3 := rotl d1 21 ^^^ e1
  let a1 := v0 + v1
  let b1 := rotl v1 13 ^^^ a1
  let c1 := v2 + v3
  let d1 := rotl v3 16 ^^^ c1
  let e1 := rotl a1 32 + d1
  let f1 := c1 + b1
  let v0 := e1
  let v1 := rotl b1 17 ^^^ f1
  let v2 := rotl f1 32
  let v3 := rotl d1 21 ^^^ e1
  let a1 := v0 + v1
  let b1 := rotl v1 13 ^^^ a1
  let c1 := v2 + v3
  let d1 := rotl v3 16 ^^^ c1
  let e1 := rotl a1 32 + d1
  let f1 := c1 + b1
  let v0 := e1
  let v1 := rotl b1 17 ^^^ f1
  let v2 := rotl f1 32
  let v3 := rotl d1 21 ^^^ e1
  v0 ^^^ v1 ^^^ v2 ^^^ v3

end SipHash
