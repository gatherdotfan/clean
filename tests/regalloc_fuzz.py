#!/usr/bin/env python3
"""Random programs for leanc's register-allocating backend: each is compiled with and without --regalloc and
run both ways, and the two runs must print the same lines and exit the same way.

  tests/regalloc_fuzz.py [--seed N] [--programs N] [--functions N] [--leanc PATH] [--run PREFIX] [--keep DIR]

A program is a chain of functions over UInt8, UInt32, UInt64, Nat and Bool: arithmetic, shifts, comparisons,
conversions, if, match on numbers, let, mutable variables, for and while loops with break and early return,
and calls to the functions before it. main prints every function's result on a few inputs. A program whose
gen.c build fails to compile is the generator's fault and is counted apart; one whose two builds disagree is
kept in --keep (default build/regalloc-fuzz) with its seed.

The shapes grow with what the backend covers (the scalar subset for now)."""
import argparse
import os
import random
import subprocess
import sys

TYPES = ["UInt64", "UInt32", "UInt8", "Nat", "Bool"]
NUM = ["UInt64", "UInt32", "UInt8", "Nat"]
BITS = {"UInt64": 64, "UInt32": 32, "UInt8": 8}


def lit(r, t):
    if t == "Bool":
        return r.choice(["true", "false"])
    if t == "Nat":
        return str(r.choice([0, 1, 2, 3, 7, 10, 64, 255, 1000, r.randrange(0, 100000)]))
    b = BITS[t]
    v = r.choice([0, 1, 2, 3, 31, 32, 63, 64, (1 << b) - 1, (1 << (b - 1)), r.randrange(0, 1 << b), r.randrange(0, 256)])
    return f"({v % (1 << b)} : {t})"


class Gen:
    def __init__(self, r):
        self.r = r
        self.funcs = []  # (name, param types, result type)

    def var(self, env, t):
        c = [n for n, ty in env if ty == t]
        return self.r.choice(c) if c else None

    def conv(self, e, src, dst):
        if src == dst:
            return e
        if src == "Bool":
            return f"(if {e} then {lit(self.r, dst) if dst != 'Bool' else 'true'} else {lit(self.r, dst) if dst != 'Bool' else 'false'})"
        if dst == "Bool":
            return f"({e} == {lit(self.r, src)})"
        if dst == "Nat":
            return f"({e}).toNat"
        if src == "Nat":
            return f"({e}).to{dst}"
        return f"({e}).to{dst}"

    def expr(self, env, t, d):
        r = self.r
        if d <= 0 or r.random() < 0.2:
            v = self.var(env, t)
            if v and r.random() < 0.75:
                return v
            return lit(r, t)
        k = r.random()
        if t == "Bool":
            if k < 0.55:
                s = r.choice(NUM)
                op = r.choice(["==", "!=", "<", "<=", ">", ">="])
                return f"({self.expr(env, s, d - 1)} {op} {self.expr(env, s, d - 1)})"
            if k < 0.75:
                op = r.choice(["&&", "||"])
                return f"({self.expr(env, 'Bool', d - 1)} {op} {self.expr(env, 'Bool', d - 1)})"
            if k < 0.85:
                return f"(!{self.expr(env, 'Bool', d - 1)})"
        if k < 0.08:
            return f"(if {self.expr(env, 'Bool', d - 1)} then {self.expr(env, t, d - 1)} else {self.expr(env, t, d - 1)})"
        if k < 0.16 and self.funcs:
            c = [f for f in self.funcs if f[2] == t] or self.funcs
            name, ps, res = r.choice(c)
            args = " ".join(f"({self.expr(env, p, d - 2)})" for p in ps)
            return self.conv(f"({name} {args})", res, t)
        if k < 0.24:
            s = r.choice(TYPES)
            return self.conv(self.expr(env, s, d - 1), s, t)
        if t == "Bool":
            return self.expr(env, "Bool", d - 1)
        if t == "Nat":
            op = r.choices(["+", "-", "*", "/", "%", ">>>", "<<<", "&&&", "|||", "^^^"], [4, 4, 1, 2, 2, 2, 2, 2, 2, 2])[0]
            a = self.expr(env, t, d - 1)
            b = self.expr(env, t, d - 1)
            if op == "*":  # keep products small: Nat overflow stops the program (in both builds)
                a = f"({a} % 1000)"
                b = f"({b} % 1000)"
            if op == "<<<":  # mostly representable; a count of 54 or 55 may overflow, to test the check
                a = f"({a} % 1000)"
                b = f"({b} % 56)"
            if op == ">>>":
                b = f"({b} % 70)"
            return f"({a} {op} {b})"
        if k < 0.3:
            return f"(~~~{self.expr(env, t, d - 1)})"
        op = r.choice(["+", "-", "*", "/", "%", "&&&", "|||", "^^^", "<<<", ">>>"])
        if k < 0.36 and t in ("UInt64", "UInt32"):  # a rotate: gen.c's ror pattern
            v = self.var(env, t)
            if v:
                n = r.randrange(1, BITS[t])
                return f"(({v} >>> {n}) ||| ({v} <<< {BITS[t] - n}))"
        return f"({self.expr(env, t, d - 1)} {op} {self.expr(env, t, d - 1)})"

    def stmts(self, env, ret, depth, indent, in_loop):
        r = self.r
        out = []
        pad = "  " * indent
        env = list(env)
        muts = []
        for _ in range(r.randrange(1, 5)):
            k = r.random()
            if k < 0.3 or not muts:
                t = r.choice(TYPES)
                n = f"v{len(env)}"
                mut = r.random() < 0.6
                out.append(f"{pad}let {'mut ' if mut else ''}{n} : {t} := {self.expr(env, t, 3)}")
                env.append((n, t))
                if mut:
                    muts.append((n, t))
            elif k < 0.55 and depth > 0:
                n, t = r.choice(muts)
                i = f"i{len(env)}"
                if r.random() < 0.7:
                    out.append(f"{pad}for {i} in [0:{r.randrange(0, 12)}] do")
                    body_env = env + [(i, "Nat")]
                else:
                    c = f"c{len(env)}"
                    out.append(f"{pad}let mut {c} : Nat := 0")
                    out.append(f"{pad}while {c} < {r.randrange(0, 12)} do")
                    out.append(f"{pad}  {c} := {c} + 1")
                    body_env = env + [(c, "Nat")]
                    muts.append((c, "Nat"))
                out.append(f"{pad}  {n} := {self.expr(body_env, t, 3)}")
                if r.random() < 0.3:
                    out.append(f"{pad}  if {self.expr(body_env, 'Bool', 2)} then break")
                if r.random() < 0.2:
                    out.append(f"{pad}  if {self.expr(body_env, 'Bool', 2)} then continue")
                if r.random() < 0.2:
                    out.append(f"{pad}  if {self.expr(body_env, 'Bool', 2)} then return {self.expr(body_env, ret, 2)}")
                if r.random() < 0.5:
                    m2, t2 = r.choice(muts)
                    out.append(f"{pad}  {m2} := {self.expr(body_env, t2, 2)}")
            elif k < 0.7:
                n, t = r.choice(muts)
                out.append(f"{pad}if {self.expr(env, 'Bool', 2)} then")
                out.append(f"{pad}  {n} := {self.expr(env, t, 3)}")
                if r.random() < 0.5:
                    out.append(f"{pad}else")
                    out.append(f"{pad}  {n} := {self.expr(env, t, 3)}")
            elif k < 0.8:
                s = r.choice(NUM)
                sv = self.var(env, s) or lit(r, s)
                n, t = r.choice(muts)
                out.append(f"{pad}match {sv} with")
                vals = r.sample([0, 1, 2, 3, 5, 7, 255], r.randrange(1, 4))
                for v in vals:
                    out.append(f"{pad}| {v} => {n} := {self.expr(env, t, 2)}")
                out.append(f"{pad}| _ => {n} := {self.expr(env, t, 2)}")
            else:
                n, t = r.choice(muts)
                out.append(f"{pad}{n} := {self.expr(env, t, 3)}")
        out.append(f"{pad}return {self.expr(env, ret, 3)}")
        return out

    def func(self, i):
        r = self.r
        ps = [r.choice(TYPES) for _ in range(r.randrange(0, 5))]
        ret = r.choice(TYPES)
        env = [(f"p{j}", t) for j, t in enumerate(ps)]
        params = " ".join(f"(p{j} : {t})" for j, t in enumerate(ps))
        name = f"f{i}"
        if r.random() < 0.3:
            body = [f"def {name} {params} : {ret} :=", "  " + self.expr(env, ret, 5)]
        else:
            body = [f"def {name} {params} : {ret} := Id.run do"] + self.stmts(env, ret, 2, 1, False)
        self.funcs.append((name, ps, ret))
        return "\n".join(body)

    def program(self, nfuncs):
        defs = [self.func(i) for i in range(nfuncs)]
        main = ["def main : IO Unit := do"]
        for name, ps, ret in self.funcs:
            for _ in range(3):
                args = " ".join(lit(self.r, p) for p in ps)
                main.append(f'  IO.println s!"{name} {{{name} {args}}}"')
        return "\n\n".join(defs) + "\n\n" + "\n".join(main) + "\n"


def run(cmd, **kw):
    return subprocess.run(cmd, capture_output=True, **kw)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--programs", type=int, default=20)
    ap.add_argument("--functions", type=int, default=30)
    ap.add_argument("--leanc", default="build/leanc")
    ap.add_argument("--run", default="")
    ap.add_argument("--keep", default="build/regalloc-fuzz")
    a = ap.parse_args()
    os.makedirs(a.keep, exist_ok=True)
    pre = a.run.split()
    same = differ = bad = funcs = 0
    for p in range(a.programs):
        seed = a.seed + p
        src = Gen(random.Random(seed)).program(a.functions)
        base = os.path.join(a.keep, f"fuzz{seed}")
        with open(base + ".lean", "w") as f:
            f.write(src)
        res = {}
        for side, flags in (("old", []), ("new", ["--regalloc", "-v"])):
            c = run(pre + [a.leanc] + flags + ["-I", "rt", "-I", "lib", "-o", f"{base}.{side}", base + ".lean"])
            if c.returncode != 0:
                res[side] = None
                if side == "old":
                    break
                res[side] = ("compile failed", c.stderr.decode(errors="replace"), 255)
                continue
            if side == "new":
                for line in c.stderr.decode(errors="replace").splitlines():
                    if "register-allocating backend:" in line:
                        funcs += int(line.split(":")[2].split()[0])
            try:
                x = run(pre + [f"{base}.{side}"], timeout=60)
                res[side] = (x.stdout, x.stderr, x.returncode)
            except subprocess.TimeoutExpired:
                res[side] = ("timeout", "", -1)
        if res.get("old") is None:
            bad += 1
            print(f"seed {seed}: gen.c does not compile it (the generator's fault)")
            continue
        if res["old"] == res["new"]:
            same += 1
            for side in ("old", "new"):
                os.remove(f"{base}.{side}")
            os.remove(base + ".lean")
        else:
            differ += 1
            print(f"seed {seed}: DIFFERS (kept {base}.lean)")
            o, n = res["old"], res["new"]
            print(f"  exit {o[2]} vs {n[2]}")
            ol = o[0].splitlines() if isinstance(o[0], bytes) else [o[0]]
            nl = n[0].splitlines() if isinstance(n[0], bytes) else [n[0]]
            for x, y in zip(ol, nl):
                if x != y:
                    print(f"  {x!r} vs {y!r}")
                    break
            if o[1] != n[1]:
                print(f"  stderr {o[1][:200]!r} vs {n[1][:200]!r}")
    print(f"{same} same, {differ} differ, {bad} not compiled by gen.c; --regalloc compiled {funcs} functions")
    sys.exit(1 if differ else 0)


if __name__ == "__main__":
    main()
