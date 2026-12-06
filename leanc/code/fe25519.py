#!/usr/bin/env python3
"""Writes the machine code gen.c puts in the place of `Ed25519.Fe.Machine.mul`, `.sq`, `.add` and `.sub`
(lib/Crypto/Ed25519.lean, where `Fe.Ref` has the Lean they stand for), as four functions. They follow that Lean
step by step and give the same five words for every input, including those for which the Lean lets a word wrap
around. gen.c's `code_fe_*` arrays are made from it by:

  python3 leanc/code/fe25519.py > fe25519.s
  clang -target x86_64-linux-gnu -c fe25519.s -o fe25519.o
  python3 leanc/code/blob.py fe25519.o fe_mul fe_sq fe_add fe_sub

and `make check-fe25519` checks that they still are.

A field element is a `Fe` object: its five limbs (radix 2^51) are the words at +16 to +48. Each function takes
the address of the result's object in rdi and those of the operands in rsi (and rdx), writes the result's
limbs, and returns rdi in rax. It reads every limb of the operands before it writes any of the result's, so
that the result may be one of them. It keeps rbx, rbp and r12 to r15 (it saves those it uses) and may change
every other register and the flags.

They need BMI2 (`mulx`, `shrx`, `bzhi`): `Fast.bmi2` says whether the processor has it.

How they follow the Lean:
* mul and sq: column k is the sum, modulo 2^128, of the 64x64-bit products of weight 2^(51k), which the Lean
  keeps as `lo` and `hi` (each product added to `lo`, its high half and the carry out of `lo` to `hi`, both
  modulo 2^64). A sum modulo 2^128 does not depend on the order of its terms, so here each column starts with
  the carry from the one before (which the Lean adds after the products, as `lo + c` and `hi` plus its carry)
  and then adds the products, by add and adc. The factors the Lean makes by multiplying a limb by 2, 19 or 38
  (modulo 2^64) are made the same way, by imul. What a column passes on, `(lo >>> 51) ||| (hi <<< 13)`, is
  `shrd lo, hi, 51`; what it keeps, `lo &&& mask51`, is `bzhi` of 51 bits. At the end, `r0 + 19 * c` (modulo
  2^64) and its carry into r1, as in the Lean.
* add and sub: the five sums (for sub, `a + 2p - b`, limb by limb, modulo 2^64), then `Fe.Ref.carry`
  instruction by instruction.
"""

SHIFT = "51"
OFF = 16  # the first limb's place in an `Fe` object


def limb(base, i):
    return "[%s + %d]" % (base, OFF + 8 * i)


def columns(out, cols, factor, kept, idx, acc, hi, tl, th):
    """The columns of a product, each a list of products (x, y) whose two factors `factor` loads. Column k's
    limb goes to kept[k]; acc[k % 2] holds column k's low word, and then what it passes on."""
    for k, col in enumerate(cols):
        lo, carry = acc[k % 2], acc[(k + 1) % 2]
        for n, (x, y) in enumerate(col):
            # rdx := one factor; then the 128-bit product of it and the other
            load, other = factor(x, y)
            out += ["  " + load]
            if n == 0:
                out += ["  mulx %s, %s, %s" % (hi, lo, other)]
                if k > 0:
                    out += ["  add %s, %s" % (lo, carry), "  adc %s, 0" % hi]
            else:
                out += ["  mulx %s, %s, %s" % (th, tl, other), "  add %s, %s" % (lo, tl), "  adc %s, %s" % (hi, th)]
        out += ["  bzhi %s, %s, %s" % (kept[k], lo, idx), "  shrd %s, %s, %s" % (lo, hi, SHIFT)]
    return acc[(len(cols) - 1) % 2]


def finish(out, carry, kept, idx, tmp):
    """r0 + 19 * c, its low 51 bits, and the rest added to r1; then the five limbs to [rdi]."""
    r0, r1 = kept[0], kept[1]
    out += ["  imul %s, %s, 19" % (carry, carry), "  add %s, %s" % (r0, carry)]
    out += ["  shrx %s, %s, %s" % (tmp, r0, idx), "  add %s, %s" % (r1, tmp), "  bzhi %s, %s, %s" % (r0, r0, idx)]
    out += ["  mov %s, %s" % (limb("rdi", i), kept[i]) for i in range(5)]
    out += ["  mov rax, rdi"]


def fe_mul():
    # rdi = r, rsi = a, rcx = b. Columns in rax/rbx and rbp, products in r8/r9, 51 in r10, limbs kept in r11 to
    # r14 (and r8 for the last, once the products are done).
    saved = ["rbx", "rbp", "r12", "r13", "r14"]
    out = ["fe_mul:"]
    out += ["  push %s" % r for r in saved]
    out += ["  mov rcx, rdx", "  mov r10d, " + SHIFT]
    # (i, j, t): a's limb i times b's limb j, times 19 if t (Fe.Ref.mul's b1t to b4t), in the Lean's order
    cols = [
        [(0, 0, 0), (1, 4, 1), (2, 3, 1), (3, 2, 1), (4, 1, 1)],
        [(0, 1, 0), (1, 0, 0), (2, 4, 1), (3, 3, 1), (4, 2, 1)],
        [(0, 2, 0), (1, 1, 0), (2, 0, 0), (3, 4, 1), (4, 3, 1)],
        [(0, 3, 0), (1, 2, 0), (2, 1, 0), (3, 0, 0), (4, 4, 1)],
        [(0, 4, 0), (1, 3, 0), (2, 2, 0), (3, 1, 0), (4, 0, 0)],
    ]

    def factor(x, y):
        i, (j, t) = x, y
        if t:
            return "imul rdx, %s, 19" % limb("rcx", j), limb("rsi", i)
        return "mov rdx, %s" % limb("rsi", i), limb("rcx", j)

    kept = ["r11", "r12", "r13", "r14", "r8"]
    cols = [[(i, (j, t)) for i, j, t in col] for col in cols]
    carry = columns(out, cols, factor, kept, "r10", ["rax", "rbx"], "rbp", "r8", "r9")
    finish(out, carry, kept, "r10", "r9")
    out += ["  pop %s" % r for r in reversed(saved)]
    out += ["  ret"]
    return out


def fe_sq():
    # rdi = r, rsi = a. Columns in rax/rbx and rbp, products in r8/r9, 51 in r10, limbs kept in r11, rcx, r12,
    # r13 (and r8 for the last).
    saved = ["rbx", "rbp", "r12", "r13"]
    out = ["fe_sq:"]
    out += ["  push %s" % r for r in saved]
    out += ["  mov r10d, " + SHIFT]
    # (i, j, m): a's limb i times (a's limb j times m), as Fe.Ref.sq has them: d1 to d4 are a's limbs times 2,
    # a3t and a4t times 19, d3t and d4t times 38
    cols = [
        [(0, 0, 1), (1, 4, 38), (2, 3, 38)],
        [(0, 1, 2), (2, 4, 38), (3, 3, 19)],
        [(0, 2, 2), (1, 1, 1), (3, 4, 38)],
        [(0, 3, 2), (1, 2, 2), (4, 4, 19)],
        [(0, 4, 2), (1, 3, 2), (2, 2, 1)],
    ]

    def factor(x, y):
        i, (j, m) = x, y
        if m != 1:
            return "imul rdx, %s, %d" % (limb("rsi", j), m), limb("rsi", i)
        if i == j:
            return "mov rdx, %s" % limb("rsi", i), "rdx"
        return "mov rdx, %s" % limb("rsi", i), limb("rsi", j)

    kept = ["r11", "rcx", "r12", "r13", "r8"]
    cols = [[(i, (j, m)) for i, j, m in col] for col in cols]
    carry = columns(out, cols, factor, kept, "r10", ["rax", "rbx"], "rbp", "r8", "r9")
    finish(out, carry, kept, "r10", "r9")
    out += ["  pop %s" % r for r in reversed(saved)]
    out += ["  ret"]
    return out


def fe_add_sub(name, add):
    # rdi = r, rsi = a, rdx = b. The limbs in r8, r9, r10, r11, rax; 51 in rcx; rdx for what a limb passes on.
    r = ["r8", "r9", "r10", "r11", "rax"]
    out = [name + ":"]
    if add:
        for i in range(5):
            out += ["  mov %s, %s" % (r[i], limb("rsi", i)), "  add %s, %s" % (r[i], limb("rdx", i))]
    else:
        # a + 2p - b: 2p's limbs are 0xfffffffffffda (= 0xffffffffffffe - 0x24) and four times 0xffffffffffffe
        out += ["  movabs rcx, 0xffffffffffffe"]
        for i in range(5):
            out += ["  mov %s, %s" % (r[i], limb("rsi", i)), "  add %s, rcx" % r[i], "  sub %s, %s" % (r[i], limb("rdx", i))]
            if i == 0:
                out += ["  sub %s, 0x24" % r[0]]
    out += ["  mov ecx, " + SHIFT]
    # r1 += r0 >>> 51, ..., r4 += r3 >>> 51
    for i in range(4):
        out += ["  shrx rdx, %s, rcx" % r[i], "  add %s, rdx" % r[i + 1]]
    # t0 := (r0 &&& mask51) + 19 * (r4 >>> 51); t1 := (r1 &&& mask51) + (t0 >>> 51)
    out += ["  shrx rdx, %s, rcx" % r[4], "  imul rdx, rdx, 19", "  bzhi %s, %s, rcx" % (r[0], r[0]),
            "  add %s, rdx" % r[0]]
    out += ["  shrx rdx, %s, rcx" % r[0], "  bzhi %s, %s, rcx" % (r[1], r[1]), "  add %s, rdx" % r[1]]
    # ⟨t0 &&& mask51, t1, r2 &&& mask51, r3 &&& mask51, r4 &&& mask51⟩
    for i in (0, 2, 3, 4):
        out += ["  bzhi %s, %s, rcx" % (r[i], r[i])]
    out += ["  mov %s, %s" % (limb("rdi", i), r[i]) for i in range(5)]
    out += ["  mov rax, rdi", "  ret"]
    return out


def main():
    names = ["fe_mul", "fe_sq", "fe_add", "fe_sub"]
    lines = [".intel_syntax noprefix", ".text"]
    for name in names:
        lines += [".globl " + name, ".type %s, @function" % name]
    bodies = [fe_mul(), fe_sq(), fe_add_sub("fe_add", True), fe_add_sub("fe_sub", False)]
    for name, body in zip(names, bodies):
        lines += body
        lines += [".size %s, . - %s" % (name, name)]
    print("\n".join(lines))


main()
