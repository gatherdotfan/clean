#!/usr/bin/env python3
"""Writes the machine code gen.c puts in the place of Ed25519's point operations (lib/Crypto/Ed25519.lean):
`Proj.Machine.dbl`, `Completed.Machine.toProj` and `.toPoint`, `Point.Machine.addCached` and `.subCached`.
Each is the Lean definition it stands for (`Proj.Ref.dbl` and the others), field operation for field
operation, and each field operation is the one leanc/code/fe25519.py writes for `Fe.Machine` (it says how
they follow `Fe.Ref`), with its operands and its result in memory wherever they are: in a field element of
an operand or of the result, or in a slot of the routine's own frame. gen.c's `code_pt_*` arrays are made
from it by:

  python3 leanc/code/ed25519_points.py > points.s
  clang -target x86_64-linux-gnu -c points.s -o points.o
  python3 leanc/code/blob.py points.o pt_dbl pt_to_proj pt_to_point pt_add_cached pt_sub_cached

and `make check-points` checks that they still are.

A point's coordinates are `Fe` objects, each held by the point's object: field k of an object is the word at
+16 + 8k, and a field element's five limbs (radix 2^51) are the words at +16 to +48. Each function takes the
address of the result's object in rdi, whose fields gen.c has already pointed at new field elements, and those
of the operands in rsi (and rdx); it writes the result's limbs, returns rdi in rax, and keeps rbx, rbp and r12
to r15. A field element of the result is written only by the operation that makes it, and read only after.
gen.c may make a field element of the result the very one a field of the first operand holds (when nothing else
holds that operand or that field element), but only the one `SOURCE` names for it here, which each routine writes
only once its operand's field has been read for the last time.
They need BMI2 (`mulx`, `shrx`, `bzhi`), as `Fe.Machine`'s do.
"""

SHIFT = "51"
IDX = "r15"  # 51, for bzhi and shrx, the whole routine through
SAVED = ["rbx", "rbp", "r12", "r13", "r14", "r15"]
R_AT, P_AT, Q_AT = 0, 8, 16  # where the result's and the operands' addresses are kept in the frame
TMP_AT = 24  # the frame's field elements, five words each


class Fe:
    """Where a field element is: ('in', operand, k) is field k of the operand (0 = rsi's, 1 = rdx's), ('out', k)
    field k of the result, ('tmp', n) slot n of the frame."""

    def __init__(self, *where):
        self.where = where


def IN(op, k):
    return Fe("in", op, k)


def OUT(k):
    return Fe("out", k)


def TMP(n):
    return Fe("tmp", n)


def place(out, fe, reg):
    """The address of fe's first limb, as a base register and a displacement; loads `reg` if it must."""
    w = fe.where
    if w[0] == "tmp":
        return "rsp", TMP_AT + 40 * w[1]
    obj, k = ((P_AT, Q_AT)[w[1]], w[2]) if w[0] == "in" else (R_AT, w[1])
    out += ["  mov %s, [rsp + %d]" % (reg, obj), "  mov %s, [%s + %d]" % (reg, reg, 16 + 8 * k)]
    return reg, 16


def limb(at, i):
    return "[%s + %d]" % (at[0], at[1] + 8 * i)


def columns(out, cols, factor, kept, acc, hi, tl, th):
    """The columns of a product, each a list of products whose two factors `factor` loads. Column k's limb
    goes to kept[k]; acc[k % 2] holds column k's low word, and then what it passes on."""
    for k, col in enumerate(cols):
        lo, carry = acc[k % 2], acc[(k + 1) % 2]
        for n, prod in enumerate(col):
            load, other = factor(prod)
            out += ["  " + load]
            if n == 0:
                out += ["  mulx %s, %s, %s" % (hi, lo, other)]
                if k > 0:
                    out += ["  add %s, %s" % (lo, carry), "  adc %s, 0" % hi]
            else:
                out += ["  mulx %s, %s, %s" % (th, tl, other), "  add %s, %s" % (lo, tl), "  adc %s, %s" % (hi, th)]
        out += ["  bzhi %s, %s, %s" % (kept[k], lo, IDX), "  shrd %s, %s, %s" % (lo, hi, SHIFT)]
    return acc[(len(cols) - 1) % 2]


def finish(out, carry, kept, dst):
    """r0 + 19 * c, its low 51 bits, and the rest added to r1; then the five limbs to dst."""
    r0, r1 = kept[0], kept[1]
    out += ["  imul %s, %s, 19" % (carry, carry), "  add %s, %s" % (r0, carry)]
    out += ["  shrx r9, %s, %s" % (r0, IDX), "  add %s, r9" % r1, "  bzhi %s, %s, %s" % (r0, r0, IDX)]
    at = place(out, dst, "rdi")
    out += ["  mov %s, %s" % (limb(at, i), kept[i]) for i in range(5)]


# Columns in rax/rbx and rbp, products in r8/r9, limbs kept in r11 to r14 (and r8 for the last, once the products
# are done); a's address in rsi or rsp, b's in rcx or rsp, the result's in rdi or rsp.
KEPT = ["r11", "r12", "r13", "r14", "r8"]


def mul(out, dst, a, b):
    """Fe.Ref.mul: (i, j, t) is a's limb i times b's limb j, times 19 if t (b1t to b4t), in the Lean's order."""
    A, B = place(out, a, "rsi"), place(out, b, "rcx")
    cols = [
        [(0, 0, 0), (1, 4, 1), (2, 3, 1), (3, 2, 1), (4, 1, 1)],
        [(0, 1, 0), (1, 0, 0), (2, 4, 1), (3, 3, 1), (4, 2, 1)],
        [(0, 2, 0), (1, 1, 0), (2, 0, 0), (3, 4, 1), (4, 3, 1)],
        [(0, 3, 0), (1, 2, 0), (2, 1, 0), (3, 0, 0), (4, 4, 1)],
        [(0, 4, 0), (1, 3, 0), (2, 2, 0), (3, 1, 0), (4, 0, 0)],
    ]

    def factor(p):
        i, j, t = p
        if t:
            return "imul rdx, %s, 19" % limb(B, j), limb(A, i)
        return "mov rdx, %s" % limb(A, i), limb(B, j)

    carry = columns(out, cols, factor, KEPT, ["rax", "rbx"], "rbp", "r8", "r9")
    finish(out, carry, KEPT, dst)


def sq(out, dst, a):
    """Fe.Ref.sq: (i, j, m) is a's limb i times (a's limb j times m): d1 to d4 are a's limbs times 2, a3t and a4t
    times 19, d3t and d4t times 38."""
    A = place(out, a, "rsi")
    cols = [
        [(0, 0, 1), (1, 4, 38), (2, 3, 38)],
        [(0, 1, 2), (2, 4, 38), (3, 3, 19)],
        [(0, 2, 2), (1, 1, 1), (3, 4, 38)],
        [(0, 3, 2), (1, 2, 2), (4, 4, 19)],
        [(0, 4, 2), (1, 3, 2), (2, 2, 1)],
    ]

    def factor(p):
        i, j, m = p
        if m != 1:
            return "imul rdx, %s, %d" % (limb(A, j), m), limb(A, i)
        if i == j:
            return "mov rdx, %s" % limb(A, i), "rdx"
        return "mov rdx, %s" % limb(A, i), limb(A, j)

    carry = columns(out, cols, factor, KEPT, ["rax", "rbx"], "rbp", "r8", "r9")
    finish(out, carry, KEPT, dst)


def add_sub(out, dst, a, b, add):
    """Fe.Ref.add, or Fe.Ref.sub (a + 2p - b, limb by limb), then Fe.Ref.carry. The limbs in r8, r9, r10, r11, rax;
    rdx for what a limb passes on; rbx for sub's 2p."""
    A, B = place(out, a, "rsi"), place(out, b, "rcx")
    r = ["r8", "r9", "r10", "r11", "rax"]
    if add:
        for i in range(5):
            out += ["  mov %s, %s" % (r[i], limb(A, i)), "  add %s, %s" % (r[i], limb(B, i))]
    else:
        # 2p's limbs are 0xfffffffffffda (= 0xffffffffffffe - 0x24) and four times 0xffffffffffffe
        out += ["  movabs rbx, 0xffffffffffffe"]
        for i in range(5):
            out += ["  mov %s, %s" % (r[i], limb(A, i)), "  add %s, rbx" % r[i], "  sub %s, %s" % (r[i], limb(B, i))]
            if i == 0:
                out += ["  sub %s, 0x24" % r[0]]
    for i in range(4):
        out += ["  shrx rdx, %s, %s" % (r[i], IDX), "  add %s, rdx" % r[i + 1]]
    out += ["  shrx rdx, %s, %s" % (r[4], IDX), "  imul rdx, rdx, 19", "  bzhi %s, %s, %s" % (r[0], r[0], IDX),
            "  add %s, rdx" % r[0]]
    out += ["  shrx rdx, %s, %s" % (r[0], IDX), "  bzhi %s, %s, %s" % (r[1], r[1], IDX), "  add %s, rdx" % r[1]]
    for i in (0, 2, 3, 4):
        out += ["  bzhi %s, %s, %s" % (r[i], r[i], IDX)]
    D = place(out, dst, "rdi")
    out += ["  mov %s, %s" % (limb(D, i), r[i]) for i in range(5)]


def copy(out, dst, src):
    """dst := src, five words."""
    S = place(out, src, "rsi")
    D = place(out, dst, "rdi")
    for i in range(5):
        out += ["  mov rax, %s" % limb(S, i), "  mov %s, rax" % limb(D, i)]


def routine(name, ntmp, body):
    frame = TMP_AT + 40 * ntmp
    out = [name + ":"]
    out += ["  push %s" % r for r in SAVED]
    out += ["  sub rsp, %d" % frame]
    out += ["  mov [rsp + %d], rdi" % R_AT, "  mov [rsp + %d], rsi" % P_AT, "  mov [rsp + %d], rdx" % Q_AT]
    out += ["  mov %sd, %s" % (IDX, SHIFT)]
    body(out)
    out += ["  mov rax, [rsp + %d]" % R_AT, "  add rsp, %d" % frame]
    out += ["  pop %s" % r for r in reversed(SAVED)]
    out += ["  ret"]
    return out


def dbl(out):
    # Proj.Ref.dbl, p = ⟨x, y, z⟩: ⟨e, f, g, h⟩
    x, y, z = IN(0, 0), IN(0, 1), IN(0, 2)
    a, b, zz, c, xy, s = TMP(0), TMP(1), TMP(2), TMP(3), TMP(4), TMP(5)
    e, f, g, h = OUT(0), OUT(1), OUT(2), OUT(3)
    sq(out, a, x)
    sq(out, b, y)
    sq(out, zz, z)
    add_sub(out, c, zz, zz, True)
    add_sub(out, h, a, b, True)
    add_sub(out, xy, x, y, True)
    sq(out, s, xy)
    add_sub(out, e, h, s, False)
    add_sub(out, g, a, b, False)
    add_sub(out, f, c, g, True)


def to_proj(out):
    # Completed.Ref.toProj, c = ⟨e, f, g, h⟩: ⟨e·f, g·h, f·g⟩
    e, f, g, h = IN(0, 0), IN(0, 1), IN(0, 2), IN(0, 3)
    mul(out, OUT(0), e, f)
    mul(out, OUT(1), g, h)
    mul(out, OUT(2), f, g)


def to_point(out):
    # Completed.Ref.toPoint: ⟨e·f, g·h, f·g, e·h⟩. Each of e, f, g, h is read twice, so e·f waits in the frame
    # until h, the field element it may go into, has been read for the last time.
    e, f, g, h = IN(0, 0), IN(0, 1), IN(0, 2), IN(0, 3)
    mul(out, TMP(0), e, f)
    mul(out, OUT(2), f, g)
    mul(out, OUT(1), g, h)
    mul(out, OUT(3), e, h)
    copy(out, OUT(0), TMP(0))


def added(minus):
    # Point.Ref.addCached (or .subCached), p = ⟨x, y, z, t⟩, q = ⟨yPlusX, yMinusX, z2, t2d⟩
    def body(out):
        x, y, z, t = IN(0, 0), IN(0, 1), IN(0, 2), IN(0, 3)
        q_plus, q_minus, z2, t2d = IN(1, 0), IN(1, 1), IN(1, 2), IN(1, 3)
        d, a, s, b, c, dd = TMP(0), TMP(1), TMP(2), TMP(3), TMP(4), TMP(5)
        add_sub(out, d, y, x, False)
        mul(out, a, d, q_plus if minus else q_minus)
        add_sub(out, s, y, x, True)
        mul(out, b, s, q_minus if minus else q_plus)
        mul(out, c, t, t2d)
        mul(out, dd, z, z2)
        add_sub(out, OUT(0), b, a, False)
        add_sub(out, OUT(1), dd, c, minus)
        add_sub(out, OUT(2), dd, c, not minus)
        add_sub(out, OUT(3), b, a, True)
    return body


# For each routine, the field of the first operand whose field element each field of the result may take over
# (None: none), as gen.c's `pt_code` has them: dbl's e, g, h take x's, y's, z's (f is new); toProj's x, y, z take
# e's, h's, f's; toPoint's x, y, z, t take h's, g's, f's, e's; addCached's and subCached's take p's in order.
SOURCE = {"pt_dbl": [0, None, 1, 2], "pt_to_proj": [0, 3, 1], "pt_to_point": [3, 2, 1, 0],
          "pt_add_cached": [0, 1, 2, 3], "pt_sub_cached": [0, 1, 2, 3]}


def main():
    names = ["pt_dbl", "pt_to_proj", "pt_to_point", "pt_add_cached", "pt_sub_cached"]
    bodies = [routine("pt_dbl", 6, dbl), routine("pt_to_proj", 0, to_proj), routine("pt_to_point", 1, to_point),
              routine("pt_add_cached", 6, added(False)), routine("pt_sub_cached", 6, added(True))]
    lines = [".intel_syntax noprefix", ".text"]
    for name in names:
        lines += [".globl " + name, ".type %s, @function" % name]
    for name, body in zip(names, bodies):
        lines += body
        lines += [".size %s, . - %s" % (name, name)]
    print("\n".join(lines))


main()
