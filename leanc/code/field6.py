#!/usr/bin/env python3
"""Writes leanc/code/field6.s: the machine code gen.c puts in the place of `Fast.mulMont6`, `Fast.addMod6` and
`Fast.subMod6` (lib/Fast.lean, where the Lean they stand for is), as three functions of the System V ABI.
They follow that Lean step by step and give the same six words for every input, including those for which
the Lean lets a top word wrap around. gen.c's `code_*` arrays are made from it by:

  python3 leanc/code/field6.py > field6.s
  clang -target x86_64-linux-gnu -c field6.s -o field6.o
  python3 leanc/code/blob.py field6.o mul_mont6 add_mod6 sub_mod6

and `make check-field6` checks that they still are.

Numbers are six 64-bit words, least significant first.

mul_mont6(r, x, y, m, inv) needs mulx (BMI2) and adcx/adox (ADX): `Fast.adx` says whether the processor has
them. Each of its six rounds adds x times a word of y to the running total t, in two chains of additions at
once (the low halves of the products by adcx, which carries in CF, the high halves by adox, which carries in
OF), then adds q times m, for q = t0 * inv, the same way, and drops the lowest word. t is seven words during
a round; the top one is what the Lean calls `c5 + d5`, and a carry out of it is dropped, as the Lean drops
it. At the end m is taken off once if t is at least m.
"""

T_REGS = ["rbx", "r9", "r10", "r11", "r12", "r13", "r14"]  # the running total, rotated each round
SAVED = ["rbx", "rbp", "r12", "r13", "r14", "r15"]


def mul_mont6():
    out = ["mul_mont6:"]
    # rdi = r, rsi = x, rdx = y, rcx = m, r8 = inv. rbp is kept at zero, r15 holds y, inv is at [rsp].
    out += ["  push %s" % r for r in SAVED]
    out += ["  push r8", "  mov r15, rdx", "  xor ebp, ebp"]
    t = list(T_REGS)
    out += ["  xor %s, %s" % (r, r) for r in t[:6]]
    for i in range(6):
        # t6 := 0 (and CF = OF = 0); then t += x * y[i]
        out += ["  xor %s, %s" % (t[6], t[6]), "  mov rdx, [r15 + %d]" % (8 * i)]
        for j in range(6):
            out += ["  mulx r8, rax, [rsi + %d]" % (8 * j), "  adcx %s, rax" % t[j], "  adox %s, r8" % t[j + 1]]
        out += ["  adcx %s, rbp" % t[6]]
        # q := t0 * inv; t += q * m (a carry out of t6 dropped); then the lowest word is dropped
        out += ["  mov rdx, %s" % t[0], "  imul rdx, [rsp]", "  xor eax, eax"]
        for j in range(6):
            out += ["  mulx r8, rax, [rcx + %d]" % (8 * j), "  adcx %s, rax" % t[j], "  adox %s, r8" % t[j + 1]]
        out += ["  adcx %s, rbp" % t[6]]
        t = t[1:] + t[:1]
    # e := t - m; r := e if that borrowed nothing, else t
    e = ["rax", "rdx", "rsi", "r15", "rbp", "r8"]
    for j in range(6):
        out += ["  mov %s, %s" % (e[j], t[j]), "  %s %s, [rcx + %d]" % ("sub" if j == 0 else "sbb", e[j], 8 * j)]
    for j in range(6):
        out += ["  cmovnc %s, %s" % (t[j], e[j])]
    for j in range(6):
        out += ["  mov [rdi + %d], %s" % (8 * j, t[j])]
    out += ["  pop r8"]
    out += ["  pop %s" % r for r in reversed(SAVED)]
    out += ["  ret"]
    return out


def add_sub_mod6(name, add):
    # rdi = r, rsi = a, rdx = b, rcx = m. The words in rax, r8, r9, r10, r11, rsi (a's address is done with
    # by the time its last word is loaded).
    s = ["rax", "r8", "r9", "r10", "r11", "rsi"]
    out = [name + ":"]
    op0, op = ("add", "adc") if add else ("sub", "sbb")
    for j in range(6):
        out += ["  mov %s, [rsi + %d]" % (s[j], 8 * j), "  %s %s, [rdx + %d]" % (op0 if j == 0 else op, s[j], 8 * j)]
    if add:
        # (the carry out of the top word dropped) s, and s - m: s back where that borrowed
        out += ["  mov [rdi + %d], %s" % (8 * j, s[j]) for j in range(6)]
        out += ["  %s %s, [rcx + %d]" % ("sub" if j == 0 else "sbb", s[j], 8 * j) for j in range(6)]
        out += ["  cmovc %s, [rdi + %d]" % (s[j], 8 * j) for j in range(6)]
    else:
        # rdx := all ones if a - b borrowed; then d + m (the carry out of the top dropped), d back where it did not
        out += ["  sbb rdx, rdx"]
        out += ["  mov [rdi + %d], %s" % (8 * j, s[j]) for j in range(6)]
        out += ["  %s %s, [rcx + %d]" % ("add" if j == 0 else "adc", s[j], 8 * j) for j in range(6)]
        out += ["  test rdx, rdx"]
        out += ["  cmovz %s, [rdi + %d]" % (s[j], 8 * j) for j in range(6)]
    out += ["  mov [rdi + %d], %s" % (8 * j, s[j]) for j in range(6)]
    out += ["  ret"]
    return out


def main():
    lines = [".intel_syntax noprefix", ".text"]
    for name in ["mul_mont6", "add_mod6", "sub_mod6"]:
        lines += [".globl " + name, ".type %s, @function" % name]
    lines += mul_mont6()
    lines += [".size mul_mont6, . - mul_mont6"]
    lines += add_sub_mod6("add_mod6", True)
    lines += [".size add_mod6, . - add_mod6"]
    lines += add_sub_mod6("sub_mod6", False)
    lines += [".size sub_mod6, . - sub_mod6"]
    print("\n".join(lines))


main()
