// The register-allocating backend (`leanc --regalloc`).
//
// gen.c walks the typed IR once and puts every intermediate value in rax, the stack or a frame slot. This
// backend lowers a function to a linear IR over virtual registers, finds where each one is live, and gives
// them machine registers by linear scan (Poletto and Sarkar), spilling to frame slots when there are too few.
//
// It keeps gen.c's contract at every function boundary (arguments at [rsp + 8*i] at the call, the callee owns
// them, the result in rax, rbx, rbp and r12-r15 preserved), so functions from the two backends call each
// other freely: it compiles the functions it supports and gen.c the rest. It follows gen.c's evaluation order
// (live.c's contract: compound operands first, then the deferred ones), so every value and every reference
// count is what gen.c's code would make.
//
// What it supports so far: functions whose locals, parameters and result are all plain numbers (no heap
// objects): arithmetic with Nat's checks, comparisons, let, if, match on numbers, loops, blocks and early
// returns, calls, scalar constants, memory loads and stores, syscall, rdtsc and pause.
#include "gen.h"

int ra_funcs, ra_bytes;

// ------------------------------------------------------------------------ IR
// Operands are register numbers: below 16 a machine register (a fixed operand: a call's result, a division's
// rax and rdx, a syscall's arguments), from 16 on a virtual register.
enum { NPHYS = 16 };

enum {
  I_LABEL = 1, // label
  I_JMP,       // label
  I_JCC,       // cc, label: on the flags the instruction before set
  I_PANIC,     // cc (-1: always), imm = kind, aux = line: to the function's panic stub
  I_LI,        // d = imm (a move: the flags stay)
  I_MOV,       // d = a
  I_ALU,       // d (aux) = a: ALU_*
  I_ALUI,      // d (aux) = imm
  I_CMP,       // flags of d - a
  I_CMPI,      // flags of d - imm
  I_TEST,      // flags of d & d
  I_SETCC,     // d = cc ? 1 : 0
  I_CMOV,      // if cc: d = a
  I_IMUL,      // d *= a
  I_NOT,       // d = ~d
  I_SHI,       // d = d shifted (aux: 1 ror, 4 shl, 5 shr) by imm, w = 64-bit
  I_SHCL,      // d = d shifted by cl (rcx)
  I_TRUNC,     // d = its low aux bits (8, 16, 32)
  I_MULX,      // rdx:rax = rax * a
  I_DIVX,      // rax = rax / a (aux 0) or rax % a (aux 1), rdx being 0; imm: a may be 0 (x / 0 = 0, x % 0 = x)
  I_LOAD,      // d = zero-extended aux bits at [a + imm]
  I_STORE,     // aux bits at [a + imm] = d
  I_LDPARAM,   // d = parameter imm
  I_SUBRSP,    // rsp -= imm
  I_ADDRSP,    // rsp += imm
  I_STARG,     // [rsp + imm] = a
  I_STARGI,    // [rsp + imm] = imm2 (sign-extended 32 bits)
  I_CALL,      // aux = label
  I_GLOBAL,    // d = the value of global aux (calls its initialiser the first time)
  I_SYSCALL,
  I_RDTSC,     // rax = the time stamp counter
  I_PAUSE,
  I_RET,       // the epilogue: the result is in rax
  I_SPLD,      // d = [rbp + imm] (inserted by the allocator for a spilled register)
  I_SPST,      // [rbp + imm] = d
  I_NOP,
};

typedef struct {
  u8 op, w;
  signed char cc;
  int d, a;
  int aux;
  i64 imm, imm2;
} Ins;

static Ins *ins;
static int nins, capins;
static int nvregs;           // virtual registers are NPHYS .. nvregs-1
static Func *cur_fn;

static int newv(void) { return nvregs++; }

static Ins *emit(int op) {
  if (nins == capins) {
    int cap = capins ? capins * 2 : 1024;
    Ins *n = xalloc(sizeof(Ins) * (u64)cap);
    memcpy(n, ins, sizeof(Ins) * (u64)nins);
    ins = n;
    capins = cap;
  }
  Ins *i = &ins[nins++];
  memset(i, 0, sizeof *i);
  i->op = (u8)op;
  i->w = 1;
  return i;
}
static void e_label(int l) { emit(I_LABEL)->aux = l; }
static void e_jmp(int l) { emit(I_JMP)->aux = l; }
static void e_jcc(int cc, int l) {
  Ins *i = emit(I_JCC);
  i->cc = (signed char)cc;
  i->aux = l;
}
static void e_li(int d, u64 v) {
  Ins *i = emit(I_LI);
  i->d = d;
  i->imm = (i64)v;
}
static void e_mov(int d, int a) {
  Ins *i = emit(I_MOV);
  i->d = d;
  i->a = a;
}
static void e_alu(int op, int d, int a) {
  Ins *i = emit(I_ALU);
  i->aux = op;
  i->d = d;
  i->a = a;
}
static void e_alui(int op, int d, i64 imm) {
  Ins *i = emit(I_ALUI);
  i->aux = op;
  i->d = d;
  i->imm = imm;
}
static void e_cmp(int d, int a) {
  Ins *i = emit(I_CMP);
  i->d = d;
  i->a = a;
}
static void e_cmpi(int d, i64 imm) {
  Ins *i = emit(I_CMPI);
  i->d = d;
  i->imm = imm;
}
static void e_test(int d) { emit(I_TEST)->d = d; }
static void e_one(int op, int d) { emit(op)->d = d; }
static void e_cmov(int cc, int d, int a) {
  Ins *i = emit(I_CMOV);
  i->cc = (signed char)cc;
  i->d = d;
  i->a = a;
}
static void e_shi(int kind, bool w64, int d, int n) {
  Ins *i = emit(I_SHI);
  i->aux = kind;
  i->w = w64;
  i->d = d;
  i->imm = n;
}
static void e_shcl(int kind, bool w64, int d) {
  Ins *i = emit(I_SHCL);
  i->aux = kind;
  i->w = w64;
  i->d = d;
}
static void e_trunc(int d, int bits) {
  if (bits != 8 && bits != 16 && bits != 32) return;
  Ins *i = emit(I_TRUNC);
  i->d = d;
  i->aux = bits;
}

// What an instruction reads and writes, machine registers included, and which machine registers it clobbers
// beyond those (a call: every register a callee need not keep).
#define CALLER_SAVED ((1u << RAX) | (1u << RCX) | (1u << RDX) | (1u << RSI) | (1u << RDI) | (1u << R8) | (1u << R9) | (1u << R10) | (1u << R11))

static int ins_uses(Ins *i, int *u) {
  int n = 0;
  switch (i->op) {
  case I_MOV: u[n++] = i->a; break;
  case I_ALU: case I_CMP: case I_CMOV: case I_IMUL: u[n++] = i->d; u[n++] = i->a; break;
  case I_ALUI: case I_CMPI: case I_TEST: case I_NOT: case I_SHI: case I_TRUNC: u[n++] = i->d; break;
  case I_SHCL: u[n++] = i->d; u[n++] = RCX; break;
  case I_MULX: u[n++] = RAX; u[n++] = i->a; break;
  case I_DIVX: u[n++] = RAX; u[n++] = RDX; u[n++] = i->a; break;
  case I_LOAD: u[n++] = i->a; break;
  case I_STORE: u[n++] = i->a; u[n++] = i->d; break;
  case I_STARG: u[n++] = i->a; break;
  case I_SYSCALL: u[n++] = RAX; u[n++] = RDI; u[n++] = RSI; u[n++] = RDX; u[n++] = R10; u[n++] = R8; u[n++] = R9; break;
  case I_RET: if (i->aux) u[n++] = RAX; break;
  case I_SPST: u[n++] = i->d; break;
  }
  return n;
}
static int ins_defs(Ins *i, int *d) {
  int n = 0;
  switch (i->op) {
  case I_LI: case I_MOV: case I_ALU: case I_ALUI: case I_SETCC: case I_CMOV: case I_IMUL: case I_NOT: case I_SHI:
  case I_SHCL: case I_TRUNC: case I_LOAD: case I_LDPARAM: case I_GLOBAL: case I_SPLD:
    d[n++] = i->d;
    break;
  case I_MULX: case I_DIVX: case I_RDTSC: d[n++] = RAX; d[n++] = RDX; break;
  case I_CALL: d[n++] = RAX; break;
  case I_SYSCALL: d[n++] = RAX; break;
  }
  return n;
}
static u32 ins_clobbers(Ins *i) {
  switch (i->op) {
  case I_CALL: case I_GLOBAL: return CALLER_SAVED;
  case I_SYSCALL: return (1u << RCX) | (1u << R11);
  }
  return 0;
}

// ------------------------------------------------------------------ lowering
static int *var_reg;     // Var id -> its virtual register (0: no value)
static bool *var_mut;    // Var id -> assigned somewhere after its definition
static bool *is_var_reg; // virtual register -> it is some variable's
static int cap_isvar;
static int ret_reg, exit_label;

typedef struct RLoop {
  int brk, cont;
  struct RLoop *up;
} RLoop;
static RLoop *rloop;

static bool has_value(Type *t) {
  t = ty_strip(t);
  return t->kind != K_UNIT && t->kind != K_NEVER;
}

static int vreg_of(Var *v) {
  if (!has_value(v->type)) return 0;
  if (v->id < 0 || v->id >= cur_fn->nvars || cur_fn->vars[v->id] != v) fatal("internal: ra: a variable of another function in %s", cur_fn->name);
  if (!var_reg[v->id]) {
    var_reg[v->id] = newv();
    if (var_reg[v->id] >= cap_isvar) {
      int cap = (var_reg[v->id] > cap_isvar ? var_reg[v->id] : cap_isvar) * 2 + 256;
      bool *n = xalloc(sizeof(bool) * (u64)cap); // (bool is an int here: leanc.h)
      memcpy(n, is_var_reg, sizeof(bool) * (u64)cap_isvar);
      is_var_reg = n;
      cap_isvar = cap;
    }
    is_var_reg[var_reg[v->id]] = true;
  }
  return var_reg[v->id];
}
static bool is_varv(int v) { return v >= NPHYS && v < cap_isvar && is_var_reg[v]; }

// A register that is this value's alone, to be changed in place: a variable's is copied first.
static int own(int v) {
  if (!is_varv(v)) return v;
  int t = newv();
  e_mov(t, v);
  return t;
}

static void check(Expr *e, int cc, int kind) {
  if (e->safe != 1 && !e->kernel) {
    Ins *i = emit(I_PANIC);
    i->cc = (signed char)cc;
    i->imm = kind;
    i->aux = e->line;
  } else if (opt_keep_checks) {
    Ins *i = emit(I_PANIC);
    i->cc = (signed char)cc;
    i->imm = PANIC_PROOF;
    i->aux = e->line;
  }
}

static int lower(Expr *e);

static bool is_simple(Expr *e) {
  if (e->kind == E_INT) return e->num <= 0x7fffffffull;
  return e->kind == E_LOCAL && !ty_is_ptr(e->type);
}
static bool small(Expr *e) { return e->kind == E_INT && e->num <= 0x7fffffffull; }

// Evaluates a, then b. A variable read first and changed by the second operand's evaluation keeps the value
// it had when it was read, as in gen.c, which reads it into rax first.
static void lower_two(Expr *a, Expr *b, int *va, int *vb) {
  *va = lower(a);
  if (a->kind == E_LOCAL && var_mut[a->var->id] && !is_simple(b)) *va = own(*va);
  *vb = lower(b);
}

static int cmp_cc(int op) {
  switch (op) {
  case OP_EQ: return CC_E;
  case OP_NE: return CC_NE;
  case OP_LT: return CC_B;
  case OP_LE: return CC_BE;
  case OP_GT: return CC_A;
  default: return CC_AE;
  }
}
static bool is_cmp(Expr *e) { return e->kind == E_OP && e->num >= OP_EQ && e->num <= OP_GE; }

static void lower_cmp_flags(Expr *e) {
  Expr *a = e->args[0], *b = e->args[1];
  if (small(b)) {
    e_cmpi(lower(a), (i64)b->num);
    return;
  }
  int va, vb;
  lower_two(a, b, &va, &vb);
  e_cmp(va, vb);
}

static void lower_branch(Expr *e, int label, bool when) {
  if (is_cmp(e)) {
    lower_cmp_flags(e);
    int cc = cmp_cc((int)e->num);
    e_jcc(when ? cc : cc ^ 1, label);
    return;
  }
  if (e->kind == E_OP && e->num == OP_LNOT) {
    lower_branch(e->args[0], label, !when);
    return;
  }
  if (e->kind == E_INT) {
    if ((e->num != 0) == when) e_jmp(label);
    return;
  }
  if (e->kind == E_IF && ty_strip(e->type) == ty_bool) {
    if (e->c->kind == E_INT && e->c->num == 0) { // a && b
      if (!when) {
        lower_branch(e->a, label, false);
        lower_branch(e->b, label, false);
      } else {
        int skip = new_label();
        lower_branch(e->a, skip, false);
        lower_branch(e->b, label, true);
        e_label(skip);
      }
      return;
    }
    if (e->b->kind == E_INT && e->b->num == 1) { // a || b
      if (when) {
        lower_branch(e->a, label, true);
        lower_branch(e->c, label, true);
      } else {
        int skip = new_label();
        lower_branch(e->a, skip, true);
        lower_branch(e->c, label, false);
        e_label(skip);
      }
      return;
    }
  }
  int v = lower(e);
  e_test(v);
  e_jcc(when ? CC_NE : CC_E, label);
}

static int log2_exact(u64 v) {
  if (!v || (v & (v - 1))) return -1;
  int n = 0;
  while (v >>= 1) n++;
  return n;
}

// The operator's operands in live.c's order: the compound ones first, in order, then the deferred ones
// (variables and literals), which are read when the operator runs.
static void lower_operands(Expr *e, int *vs) {
  char modes[64];
  op_modes(e, modes);
  for (int i = 0; i < e->nargs; i++)
    if (!operand_deferred(e->args[i], modes[i])) vs[i] = lower(e->args[i]);
  for (int i = 0; i < e->nargs; i++)
    if (operand_deferred(e->args[i], modes[i])) vs[i] = lower(e->args[i]);
}

static int lower_arith(Expr *e) {
  int op = (int)e->num;
  Expr *a = e->args[0], *b = e->args[1];
  Type *t = ty_strip(e->type);
  bool nat = t->kind == K_NAT;
  int bits = ty_bits(t);
  switch (op) {
  case OP_ADD: case OP_AND: case OP_OR: case OP_XOR: {
    int alu = op == OP_ADD ? ALU_ADD : op == OP_AND ? ALU_AND : op == OP_OR ? ALU_OR : ALU_XOR;
    if (!nat && (op == OP_OR || op == OP_XOR) && (bits == 32 || bits == 64) && a->kind == E_OP && b->kind == E_OP) {
      Expr *r = a->num == OP_SHR ? a : b, *l = a->num == OP_SHR ? b : a;
      if (r->num == OP_SHR && l->num == OP_SHL && r->args[1]->kind == E_INT && l->args[1]->kind == E_INT &&
          r->args[0]->kind == E_LOCAL && l->args[0]->kind == E_LOCAL && r->args[0]->var == l->args[0]->var &&
          r->args[1]->num > 0 && r->args[1]->num < (u64)bits && r->args[1]->num + l->args[1]->num == (u64)bits) {
        int v = own(lower(r->args[0]));
        e_shi(1, bits == 64, v, (int)r->args[1]->num);
        return v;
      }
    }
    int v;
    if (is_simple(b)) {
      v = own(lower(a));
      if (b->kind == E_INT) e_alui(alu, v, (i64)b->num);
      else e_alu(alu, v, lower(b));
    } else if (is_simple(a)) {
      v = own(lower(b));
      if (a->kind == E_INT) e_alui(alu, v, (i64)a->num);
      else e_alu(alu, v, lower(a));
    } else {
      int va, vb;
      lower_two(a, b, &va, &vb);
      v = own(va);
      e_alu(alu, v, vb);
    }
    if (op == OP_ADD) {
      if (nat) check(e, CC_B, PANIC_NAT_OVERFLOW);
      else e_trunc(v, bits);
    }
    return v;
  }
  case OP_SUB: {
    int v;
    if (small(b)) {
      v = own(lower(a));
      e_alui(ALU_SUB, v, (i64)b->num);
    } else {
      int va, vb;
      lower_two(a, b, &va, &vb);
      v = own(va);
      e_alu(ALU_SUB, v, vb);
    }
    if (nat) { // truncated subtraction: a - b = 0 when b > a
      int z = newv();
      e_li(z, 0);
      e_cmov(CC_B, v, z);
    } else {
      e_trunc(v, bits);
    }
    return v;
  }
  case OP_MUL: {
    int va, vb;
    lower_two(a, b, &va, &vb);
    if (nat) {
      e_mov(RAX, va);
      emit(I_MULX)->a = vb;
      check(e, CC_B, PANIC_NAT_OVERFLOW);
      int v = newv();
      e_mov(v, RAX);
      return v;
    }
    int v = own(va);
    Ins *i = emit(I_IMUL);
    i->d = v;
    i->a = vb;
    e_trunc(v, bits);
    return v;
  }
  case OP_DIV: case OP_MOD: {
    if (b->kind == E_INT && log2_exact(b->num) >= 0) {
      int v = own(lower(a));
      int k = log2_exact(b->num);
      if (op == OP_DIV) {
        if (k) e_shi(5, true, v, k);
      } else if (b->num - 1 <= 0x7fffffff) {
        e_alui(ALU_AND, v, (i64)(b->num - 1));
      } else {
        int m = newv();
        e_li(m, b->num - 1);
        e_alu(ALU_AND, v, m);
      }
      return v;
    }
    int va, vb;
    lower_two(a, b, &va, &vb);
    e_mov(RAX, va);
    e_li(RDX, 0);
    Ins *i = emit(I_DIVX);
    i->a = vb;
    i->aux = op == OP_MOD;
    i->imm = !(b->kind == E_INT && b->num != 0);
    int v = newv();
    e_mov(v, RAX);
    return v;
  }
  case OP_SHL: case OP_SHR: {
    int kind = op == OP_SHL ? 4 : 5;
    if (b->kind == E_INT) {
      int v = own(lower(a));
      u64 n = b->num;
      if (nat) {
        if (n >= 64) {
          if (op == OP_SHR) {
            e_li(v, 0);
          } else { // only 0 <<< n stays representable
            if (emits_check(e)) {
              e_test(v);
              check(e, CC_NE, PANIC_NAT_OVERFLOW);
            }
          }
        } else if (n) {
          if (op == OP_SHL && emits_check(e)) {
            int h = newv();
            e_mov(h, v);
            e_shi(5, true, h, (int)(64 - n));
            e_test(h);
            check(e, CC_NE, PANIC_NAT_OVERFLOW);
          }
          e_shi(kind, true, v, (int)n);
        }
      } else {
        n %= (u64)bits; // Lean: the shift amount is taken modulo the width
        if (n) e_shi(kind, bits == 64, v, (int)n);
        if (op == OP_SHL) e_trunc(v, bits);
      }
      return v;
    }
    int va, vb;
    lower_two(a, b, &va, &vb);
    int v = own(va);
    if (nat && op == OP_SHL && emits_check(e) && v == va) { // the check compares with va as it was
      v = newv();
      e_mov(v, va);
    }
    if (nat) {
      if (op == OP_SHR) {
        e_mov(RCX, vb);
        e_shcl(5, true, v);
        e_cmpi(RCX, 64);
        int z = newv();
        e_li(z, 0);
        e_cmov(CC_AE, v, z);
      } else {
        e_mov(RCX, vb);
        if (emits_check(e)) { // a count of 64 or more leaves 64 bits unless the number is 0: 0 <<< n = 0
          e_cmpi(RCX, 64);
          int s = newv();
          e_li(s, 0);
          e_cmov(CC_AE, s, va);
          e_test(s);
          check(e, CC_NE, PANIC_NAT_OVERFLOW);
        }
        e_shcl(4, true, v);
        if (emits_check(e)) {
          int u = newv();
          e_mov(u, v);
          e_shcl(5, true, u);
          e_cmp(u, va);
          check(e, CC_NE, PANIC_NAT_OVERFLOW);
        }
      }
    } else {
      int c = vb;
      if (bits < 32) {
        c = own(vb);
        e_alui(ALU_AND, c, bits - 1);
      }
      e_mov(RCX, c);
      e_shcl(kind, bits == 64, v);
      if (op == OP_SHL) e_trunc(v, bits);
    }
    return v;
  }
  }
  fatal("internal: ra: arithmetic op %d", op);
}

static int lower_intrin(Expr *e) {
  int vs[16];
  lower_operands(e, vs);
  int which = (int)e->num2;
  switch (which) {
  case IN_LOAD8: case IN_LOAD16: case IN_LOAD32: case IN_LOAD64: {
    static const int w[] = {8, 16, 32, 64};
    Ins *i = emit(I_LOAD);
    i->d = newv();
    i->a = vs[0];
    i->aux = w[which - IN_LOAD8];
    return i->d;
  }
  case IN_STORE8: case IN_STORE16: case IN_STORE32: case IN_STORE64: {
    static const int w[] = {8, 16, 32, 64};
    Ins *i = emit(I_STORE);
    i->a = vs[0];
    i->d = vs[1];
    i->aux = w[which - IN_STORE8];
    return 0;
  }
  case IN_SYSCALL: {
    static const int sysregs[] = {RAX, RDI, RSI, RDX, R10, R8, R9};
    for (int k = 0; k < 7; k++) e_mov(sysregs[k], vs[k]);
    emit(I_SYSCALL);
    int v = newv();
    e_mov(v, RAX);
    return v;
  }
  case IN_RDTSC: {
    emit(I_RDTSC);
    int v = newv();
    e_mov(v, RAX);
    return v;
  }
  case IN_PAUSE: emit(I_PAUSE); return 0;
  }
  fatal("internal: ra: intrinsic %d", which);
}

static int lower_op(Expr *e) {
  int op = (int)e->num;
  Type *t = ty_strip(e->type);
  switch (op) {
  case OP_ADD: case OP_SUB: case OP_MUL: case OP_DIV: case OP_MOD: case OP_AND: case OP_OR: case OP_XOR:
  case OP_SHL: case OP_SHR:
    return lower_arith(e);
  case OP_NOT: {
    int v = own(lower(e->args[0]));
    e_one(I_NOT, v);
    e_trunc(v, ty_bits(t));
    return v;
  }
  case OP_EQ: case OP_NE: case OP_LT: case OP_LE: case OP_GT: case OP_GE: {
    lower_cmp_flags(e);
    Ins *i = emit(I_SETCC);
    i->cc = (signed char)cmp_cc(op);
    i->d = newv();
    return i->d;
  }
  case OP_LNOT: {
    int v = own(lower(e->args[0]));
    e_alui(ALU_XOR, v, 1);
    return v;
  }
  case OP_CONV: {
    int from = ty_bits(e->args[0]->type), to = ty_bits(t);
    int v = lower(e->args[0]);
    if (to < from && (to == 8 || to == 16 || to == 32)) {
      v = own(v);
      e_trunc(v, to);
    }
    return v;
  }
  case OP_HOT: return lower(e->args[0]);
  case OP_MULHI: {
    int va, vb;
    lower_two(e->args[0], e->args[1], &va, &vb);
    e_mov(RAX, va);
    emit(I_MULX)->a = vb;
    int v = newv();
    e_mov(v, RDX);
    return v;
  }
  case OP_INTRIN: return lower_intrin(e);
  }
  fatal("internal: ra: op %d", op);
}

static int lower_call(Expr *e) {
  int n = e->nargs;
  char modes[64];
  op_modes(e, modes);
  if (n) emit(I_SUBRSP)->imm = 8 * n;
  for (int pass = 0; pass < 2; pass++)
    for (int i = 0; i < n; i++) {
      Expr *a = e->args[i];
      if (operand_deferred(a, modes[i]) != (pass == 1)) continue;
      if (small(a)) {
        Ins *s = emit(I_STARGI);
        s->imm = 8 * i;
        s->imm2 = (i64)a->num;
        continue;
      }
      int v = lower(a);
      if (!v) continue; // a Unit: nothing to pass
      Ins *s = emit(I_STARG);
      s->imm = 8 * i;
      s->a = v;
    }
  emit(I_CALL)->aux = fn_label(e->fn);
  if (n) emit(I_ADDRSP)->imm = 8 * n;
  if (!has_value(e->type)) return 0;
  int v = newv();
  e_mov(v, RAX);
  return v;
}

static int lower_match(Expr *e) {
  int end = new_label();
  int r = has_value(e->type) ? newv() : 0;
  for (int a = 0; a < e->narms; a++) {
    Arm *arm = &e->arms[a];
    int next = new_label();
    for (int i = 0; i < arm->npats; i++) {
      Pat *p = arm->pats[i];
      if (p->kind != P_INT) continue;
      int s = vreg_of(e->args[i]->var);
      if (p->num <= 0x7fffffff) {
        e_cmpi(s, (i64)p->num);
      } else {
        int c = newv();
        e_li(c, p->num);
        e_cmp(s, c);
      }
      e_jcc(CC_NE, next);
    }
    for (int i = 0; i < arm->npats; i++) {
      Pat *p = arm->pats[i];
      if (p->kind != P_VAR) continue;
      int pv = vreg_of(p->var);
      if (pv) e_mov(pv, vreg_of(e->args[i]->var));
    }
    int v = lower(arm->body);
    if (r && v) e_mov(r, v);
    e_jmp(end);
    e_label(next);
  }
  check(e, -1, PANIC_MATCH);
  e_label(end);
  return r;
}

static int lower(Expr *e) {
  switch (e->kind) {
  case E_INT: {
    int v = newv();
    e_li(v, e->num);
    return v;
  }
  case E_UNIT: return 0;
  case E_LOCAL: return vreg_of(e->var);
  case E_GLOBAL: {
    Ins *i = emit(I_GLOBAL);
    i->d = newv();
    i->aux = e->glob->index;
    i->imm = (i64)global_addr(e->glob);
    return i->d;
  }
  case E_CALL: return lower_call(e);
  case E_OP: return lower_op(e);
  case E_IF: {
    int r = has_value(e->type) ? newv() : 0;
    int els = new_label(), end = new_label();
    lower_branch(e->a, els, false);
    int v = lower(e->b);
    if (r && v) e_mov(r, v);
    if (e->c->kind == E_UNIT) {
      e_label(els);
      return r;
    }
    e_jmp(end);
    e_label(els);
    v = lower(e->c);
    if (r && v) e_mov(r, v);
    e_label(end);
    return r;
  }
  case E_LET: {
    int v = lower(e->a);
    int x = vreg_of(e->var);
    if (x && v) e_mov(x, v);
    return lower(e->b);
  }
  case E_SEQ: {
    int v = 0;
    for (int i = 0; i < e->nargs; i++) v = lower(e->args[i]);
    return v;
  }
  case E_ASSIGN: {
    int v = lower(e->a);
    int x = vreg_of(e->var);
    if (x && v) e_mov(x, v);
    return 0;
  }
  case E_LOOP: {
    RLoop l = {new_label(), new_label(), rloop};
    int head = new_label();
    e_label(head);
    if (e->a) lower_branch(e->a, l.brk, false);
    rloop = &l;
    lower(e->b);
    rloop = l.up;
    e_label(l.cont);
    if (e->c) lower(e->c);
    e_jmp(head);
    e_label(l.brk);
    return 0;
  }
  case E_BREAK: e_jmp(rloop->brk); return 0;
  case E_CONTINUE: e_jmp(rloop->cont); return 0;
  case E_RETURN: {
    int v = lower(e->a);
    if (e->block) {
      if (e->block->depth && v) e_mov(e->block->depth, v);
      e_jmp(e->block->label);
    } else {
      if (ret_reg && v) e_mov(ret_reg, v);
      e_jmp(exit_label);
    }
    return 0;
  }
  case E_BLOCK: {
    RLoop *save = rloop;
    rloop = NULL;
    e->label = new_label();
    e->depth = has_value(e->type) ? newv() : 0;
    int v = lower(e->a);
    if (e->depth && v) e_mov(e->depth, v);
    e_label(e->label);
    rloop = save;
    return e->depth;
  }
  case E_MATCH: return lower_match(e);
  }
  fatal("internal: ra: node %d", e->kind);
}

// ------------------------------------------------------------------ support
// Whether this backend compiles the function: everything in it is a plain number.

static bool supported(Expr *e) {
  if (!e) return true;
  switch (e->kind) {
  case E_INT: case E_UNIT: case E_BREAK: case E_CONTINUE: break;
  case E_LOCAL: if (ty_is_ptr(e->type)) return false; break;
  case E_GLOBAL: if (ty_is_ptr(e->type)) return false; break;
  case E_CALL:
    if (ty_is_ptr(e->type) || e->nargs > 60 || !e->fn) return false;
    for (int i = 0; i < e->nargs; i++)
      if (ty_is_ptr(e->args[i]->type)) return false;
    break;
  case E_OP:
    if (ty_is_ptr(e->type)) return false;
    for (int i = 0; i < e->nargs; i++)
      if (ty_is_ptr(e->args[i]->type)) return false;
    switch (e->num) {
    case OP_ADD: case OP_SUB: case OP_MUL: case OP_DIV: case OP_MOD: case OP_AND: case OP_OR: case OP_XOR:
    case OP_SHL: case OP_SHR: case OP_NOT: case OP_EQ: case OP_NE: case OP_LT: case OP_LE: case OP_GT: case OP_GE:
    case OP_LNOT: case OP_CONV: case OP_HOT: case OP_MULHI:
      break;
    case OP_INTRIN:
      switch (e->num2) {
      case IN_LOAD8: case IN_LOAD16: case IN_LOAD32: case IN_LOAD64: case IN_STORE8: case IN_STORE16:
      case IN_STORE32: case IN_STORE64: case IN_SYSCALL: case IN_RDTSC: case IN_PAUSE:
        break;
      default: return false;
      }
      break;
    default: return false;
    }
    break;
  case E_IF: case E_LET: case E_SEQ: case E_ASSIGN: case E_LOOP: case E_RETURN: case E_BLOCK: break;
  case E_MATCH:
    for (int i = 0; i < e->nargs; i++)
      if (e->args[i]->kind != E_LOCAL || ty_is_ptr(e->args[i]->type)) return false;
    for (int a = 0; a < e->narms; a++)
      for (int i = 0; i < e->arms[a].npats; i++) {
        Pat *p = e->arms[a].pats[i];
        if (p->kind != P_INT && p->kind != P_VAR && p->kind != P_WILD) return false;
        if (p->kind == P_VAR && ty_is_ptr(p->var->type)) return false;
      }
    break;
  default: return false;
  }
  if (!supported(e->a) || !supported(e->b) || !supported(e->c)) return false;
  for (int i = 0; i < e->nargs; i++)
    if (!supported(e->args[i])) return false;
  for (int i = 0; i < e->narms; i++)
    if (!supported(e->arms[i].body)) return false;
  return true;
}

bool ra_supports(Func *f) {
  if (!f->body || ty_is_ptr(f->ret)) return false;
  for (int i = 0; i < f->nvars; i++)
    if (ty_is_ptr(f->vars[i]->type)) return false;
  return supported(f->body);
}

static void mark_assigned(Expr *e) {
  if (!e) return;
  if (e->kind == E_ASSIGN && e->var) var_mut[e->var->id] = true;
  mark_assigned(e->a);
  mark_assigned(e->b);
  mark_assigned(e->c);
  for (int i = 0; i < e->nargs; i++) mark_assigned(e->args[i]);
  for (int i = 0; i < e->narms; i++) mark_assigned(e->arms[i].body);
}

// ------------------------------------------------------------------ liveness
// Positions: instruction k reads at 2k and writes at 2k+1. A register's interval runs from its first
// position to its last (one range: the holes are not kept yet).
typedef struct {
  int start, end;
  int reg;      // the machine register given, or -1 (spilled)
  int hint;     // a register that would make a move go away
  bool nospill; // a spill temporary's: short, and must get a register
} Interval;

static Interval *iv;
static i64 *spill_disp; // virtual register -> its frame slot, rbp-relative (0: none)
static int nslots_ra;   // frame slots: the kept registers' and the spills'

typedef struct {
  int first, last; // instruction range
  int succ[2], nsucc;
  u64 *in, *out, *use, *def;
} Block;

static void set_bit(u64 *s, int v) { s[v >> 6] |= 1ull << (v & 63); }
static bool get_bit(u64 *s, int v) { return (s[v >> 6] >> (v & 63)) & 1; }

// fixed[r]: the positions at which machine register r holds a value or is clobbered, as ranges
typedef struct {
  int s, e;
} Range;
static Range *fixed[NPHYS];
static int nfixed[NPHYS], capfixed[NPHYS];

static void fixed_add(int r, int s, int e) {
  if (nfixed[r] == capfixed[r]) {
    int cap = capfixed[r] ? capfixed[r] * 2 : 64;
    Range *n = xalloc(sizeof(Range) * (u64)cap);
    memcpy(n, fixed[r], sizeof(Range) * (u64)nfixed[r]);
    fixed[r] = n;
    capfixed[r] = cap;
  }
  fixed[r][nfixed[r]++] = (Range){s, e};
}
static bool fixed_conflict(int r, int s, int e) {
  for (int k = 0; k < nfixed[r]; k++)
    if (fixed[r][k].s <= e && s <= fixed[r][k].e) return true;
  return false;
}

static bool is_terminator(Ins *i) { return i->op == I_JMP || i->op == I_RET || (i->op == I_PANIC && i->cc < 0); }

static void liveness(void) {
  // blocks: a label starts one, a jump or a terminator ends one
  int nb = 0;
  int *block_of_label_ins = xalloc(sizeof(int) * (u64)(nins + 1));
  Block *bl = xalloc(sizeof(Block) * (u64)(nins + 1));
  for (int k = 0; k < nins; k++) {
    if (k == 0 || ins[k].op == I_LABEL || ins[k - 1].op == I_JMP || ins[k - 1].op == I_JCC || is_terminator(&ins[k - 1])) {
      if (nb) bl[nb - 1].last = k - 1;
      bl[nb].first = k;
      nb++;
    }
    block_of_label_ins[k] = nb - 1;
  }
  if (nb) bl[nb - 1].last = nins - 1;
  // label -> block
  int lmin = 1 << 30, lmax = 0;
  for (int k = 0; k < nins; k++)
    if (ins[k].op == I_LABEL) {
      if (ins[k].aux < lmin) lmin = ins[k].aux;
      if (ins[k].aux > lmax) lmax = ins[k].aux;
    }
  int *lblock = lmax >= lmin ? xalloc(sizeof(int) * (u64)(lmax - lmin + 1)) : NULL;
  for (int k = 0; k < nins; k++)
    if (ins[k].op == I_LABEL) lblock[ins[k].aux - lmin] = block_of_label_ins[k];
  for (int b = 0; b < nb; b++) {
    Ins *t = &ins[bl[b].last];
    bl[b].nsucc = 0;
    if (t->op == I_JMP || t->op == I_JCC) {
      if (t->aux < lmin || t->aux > lmax) fatal("internal: ra: jump to a label outside the function");
      bl[b].succ[bl[b].nsucc++] = lblock[t->aux - lmin];
    }
    if (!is_terminator(t) && b + 1 < nb) bl[b].succ[bl[b].nsucc++] = b + 1;
  }
  int words = (nvregs + 63) / 64;
  for (int b = 0; b < nb; b++) {
    bl[b].in = xalloc(8 * (u64)words);
    bl[b].out = xalloc(8 * (u64)words);
    bl[b].use = xalloc(8 * (u64)words);
    bl[b].def = xalloc(8 * (u64)words);
    for (int k = bl[b].first; k <= bl[b].last; k++) {
      int r[8], n = ins_uses(&ins[k], r);
      for (int j = 0; j < n; j++)
        if (r[j] >= NPHYS && !get_bit(bl[b].def, r[j])) set_bit(bl[b].use, r[j]);
      n = ins_defs(&ins[k], r);
      for (int j = 0; j < n; j++)
        if (r[j] >= NPHYS) set_bit(bl[b].def, r[j]);
    }
  }
  for (bool changed = true; changed;) {
    changed = false;
    for (int b = nb - 1; b >= 0; b--) {
      for (int s = 0; s < bl[b].nsucc; s++) {
        u64 *si = bl[bl[b].succ[s]].in;
        for (int w = 0; w < words; w++) bl[b].out[w] |= si[w];
      }
      for (int w = 0; w < words; w++) {
        u64 n = bl[b].use[w] | (bl[b].out[w] & ~bl[b].def[w]);
        if (n != bl[b].in[w]) bl[b].in[w] = n, changed = true;
      }
    }
  }
  for (int v = 0; v < nvregs; v++) iv[v].start = 1 << 30, iv[v].end = -1;
  for (int b = 0; b < nb; b++) {
    int s = 2 * bl[b].first, e = 2 * bl[b].last + 1;
    for (int v = NPHYS; v < nvregs; v++) {
      if (get_bit(bl[b].in, v)) {
        if (s < iv[v].start) iv[v].start = s;
        if (s > iv[v].end) iv[v].end = s;
      }
      if (get_bit(bl[b].out, v)) {
        if (e > iv[v].end) iv[v].end = e;
        if (e < iv[v].start) iv[v].start = e;
      }
    }
  }
  for (int k = 0; k < nins; k++) {
    int r[8], n = ins_uses(&ins[k], r);
    for (int j = 0; j < n; j++) {
      Interval *x = &iv[r[j]];
      if (2 * k < x->start) x->start = 2 * k;
      if (2 * k > x->end) x->end = 2 * k;
    }
    n = ins_defs(&ins[k], r);
    for (int j = 0; j < n; j++) {
      Interval *x = &iv[r[j]];
      if (2 * k + 1 < x->start) x->start = 2 * k + 1;
      if (2 * k + 1 > x->end) x->end = 2 * k + 1;
    }
  }
  // machine registers: within a block, from each write to the reads that follow it; clobbers at the read point
  for (int r = 0; r < NPHYS; r++) nfixed[r] = 0;
  int open[NPHYS];
  for (int r = 0; r < NPHYS; r++) open[r] = -1;
  for (int k = 0; k < nins; k++) {
    if (ins[k].op == I_LABEL)
      for (int r = 0; r < NPHYS; r++) open[r] = -1;
    int r[8], n = ins_uses(&ins[k], r);
    for (int j = 0; j < n; j++)
      if (r[j] < NPHYS) {
        if (open[r[j]] < 0) fatal("internal: ra: machine register %d read before it is written", r[j]);
        fixed_add(r[j], open[r[j]], 2 * k);
      }
    u32 c = ins_clobbers(&ins[k]);
    for (int q = 0; q < NPHYS; q++)
      if (c >> q & 1) fixed_add(q, 2 * k, 2 * k);
    n = ins_defs(&ins[k], r);
    for (int j = 0; j < n; j++)
      if (r[j] < NPHYS) {
        open[r[j]] = 2 * k + 1;
        fixed_add(r[j], 2 * k + 1, 2 * k + 1);
      }
  }
}

// ----------------------------------------------------------- linear scan
// Registers in the order they are handed out: those a callee may clobber first (no saving), then rbx and
// r12-r15, which the function saves in its prologue when it uses them.
static const int pool[] = {RCX, RDX, RSI, RDI, R8, R9, R10, R11, RAX, RBX, R12, R13, R14, R15};
enum { NPOOL = 14 };

static int *order;

static void sort_by_start(int n) {
  // insertion of a merge sort: stable, by start
  int *tmp = xalloc(sizeof(int) * (u64)(n + 1));
  for (int width = 1; width < n; width *= 2) {
    for (int lo = 0; lo < n; lo += 2 * width) {
      int mid = lo + width < n ? lo + width : n, hi = lo + 2 * width < n ? lo + 2 * width : n;
      int i = lo, j = mid, k = lo;
      while (i < mid && j < hi) tmp[k++] = iv[order[j]].start < iv[order[i]].start ? order[j++] : order[i++];
      while (i < mid) tmp[k++] = order[i++];
      while (j < hi) tmp[k++] = order[j++];
    }
    memcpy(order, tmp, sizeof(int) * (u64)n);
  }
}

// Returns whether every interval got a register; the others are marked spilled (reg -1).
static bool scan(void) {
  int n = 0;
  order = xalloc(sizeof(int) * (u64)(nvregs + 1));
  for (int v = NPHYS; v < nvregs; v++) {
    iv[v].reg = -2;
    if (iv[v].end >= 0 && !spill_disp[v]) order[n++] = v;
  }
  sort_by_start(n);
  // hints: a move's two sides
  for (int k = 0; k < nins; k++)
    if (ins[k].op == I_MOV) {
      int d = ins[k].d, a = ins[k].a;
      if (d >= NPHYS && a < NPHYS) iv[d].hint = a;
      else if (a >= NPHYS && d < NPHYS) iv[a].hint = d;
      else if (d >= NPHYS && a >= NPHYS) iv[d].hint = NPHYS + a; // whatever a gets
    }
  int active[NPHYS], nactive = 0; // virtual registers holding a machine register, by register
  int holder[NPHYS];
  for (int r = 0; r < NPHYS; r++) holder[r] = 0;
  bool ok = true;
  for (int q = 0; q < n; q++) {
    int v = order[q];
    Interval *x = &iv[v];
    // expire
    for (int k = 0; k < nactive;) {
      if (iv[active[k]].end < x->start) {
        holder[iv[active[k]].reg] = 0;
        active[k] = active[--nactive];
      } else {
        k++;
      }
    }
    int want = x->hint >= NPHYS ? iv[x->hint - NPHYS].reg : x->hint;
    int got = -1;
    if (want >= 0 && want < NPHYS && want != RSP && want != RBP && !holder[want] && !fixed_conflict(want, x->start, x->end))
      got = want;
    for (int k = 0; got < 0 && k < NPOOL; k++) {
      int r = pool[k];
      if (!holder[r] && !fixed_conflict(r, x->start, x->end)) got = r;
    }
    if (got < 0) {
      // spill whichever of the active ones (whose register this interval could use) ends last, if it ends
      // after this one; otherwise this one
      int best = -1;
      for (int k = 0; k < nactive; k++) {
        Interval *y = &iv[active[k]];
        if (y->nospill || fixed_conflict(y->reg, x->start, x->end)) continue;
        if (best < 0 || y->end > iv[active[best]].end) best = k;
      }
      if (best >= 0 && (iv[active[best]].end > x->end || x->nospill)) {
        int w = active[best];
        got = iv[w].reg;
        iv[w].reg = -1;
        active[best] = active[--nactive];
        ok = false;
      } else {
        if (x->nospill) fatal("internal: ra: no register for a spill temporary");
        x->reg = -1;
        ok = false;
        continue;
      }
    }
    x->reg = got;
    holder[got] = v;
    active[nactive++] = v;
  }
  return ok;
}

// Gives every spilled register a frame slot (a parameter keeps its own), and rewrites the code to load it
// before each read and store it after each write, through a short temporary of its own.
static int first_tmp; // virtual registers from here on are spill temporaries
static int *param_of; // virtual register -> 1 + parameter index (its value is the parameter's slot), or 0

static void rewrite_spills(void) {
  for (int v = NPHYS; v < nvregs; v++)
    if (iv[v].reg == -1 && !spill_disp[v]) {
      if (param_of[v]) spill_disp[v] = 16 + 8 * (i64)(param_of[v] - 1);
      else spill_disp[v] = -8 * (i64)(++nslots_ra);
    }
  Ins *old = ins;
  int nold = nins;
  ins = NULL;
  nins = capins = 0;
  for (int k = 0; k < nold; k++) {
    Ins i = old[k];
    // a parameter loaded into its own slot: nothing to do
    if (i.op == I_LDPARAM && spill_disp[i.d]) continue;
    // moves to or from a slot are loads and stores
    if (i.op == I_MOV && i.d >= NPHYS && spill_disp[i.d] && !(i.a >= NPHYS && spill_disp[i.a])) {
      Ins *s = emit(I_SPST);
      s->d = i.a;
      s->imm = spill_disp[i.d];
      continue;
    }
    if (i.op == I_MOV && i.a >= NPHYS && spill_disp[i.a] && !(i.d >= NPHYS && spill_disp[i.d])) {
      Ins *s = emit(I_SPLD);
      s->d = i.d;
      s->imm = spill_disp[i.a];
      continue;
    }
    int u[8], nu = ins_uses(&i, u), d[8], nd = ins_defs(&i, d);
    int tmp_of[4] = {0}, vreg_of_tmp[4] = {0}, nt = 0;
    // the operand fields that name a spilled register get a temporary (one per register)
    int *fields[2] = {&i.d, &i.a};
    for (int f = 0; f < 2; f++) {
      int v = *fields[f];
      if (v < NPHYS || !spill_disp[v]) continue;
      int t = -1;
      for (int j = 0; j < nt; j++)
        if (vreg_of_tmp[j] == v) t = tmp_of[j];
      if (t < 0) {
        t = newv();
        vreg_of_tmp[nt] = v;
        tmp_of[nt++] = t;
      }
      *fields[f] = t;
    }
    for (int j = 0; j < nt; j++) {
      int v = vreg_of_tmp[j];
      bool read = false;
      for (int q = 0; q < nu; q++) read |= u[q] == v;
      if (read) {
        Ins *s = emit(I_SPLD);
        s->d = tmp_of[j];
        s->imm = spill_disp[v];
      }
    }
    *emit(i.op) = i;
    for (int j = 0; j < nt; j++) {
      int v = vreg_of_tmp[j];
      bool written = false;
      for (int q = 0; q < nd; q++) written |= d[q] == v;
      if (written) {
        Ins *s = emit(I_SPST);
        s->d = tmp_of[j];
        s->imm = spill_disp[v];
      }
    }
  }
}

// ---------------------------------------------------------------- emission
static int R(int v) { return v < NPHYS ? v : iv[v].reg; }

typedef struct {
  int label, kind, line;
} RStub;
static RStub *rstubs;
static int nrstubs, caprstubs;

static int stub_label(int kind, int line) {
  for (int k = 0; k < nrstubs; k++)
    if (rstubs[k].kind == kind && rstubs[k].line == line) return rstubs[k].label;
  if (nrstubs == caprstubs) {
    int cap = caprstubs ? caprstubs * 2 : 64;
    RStub *n = xalloc(sizeof(RStub) * (u64)cap);
    memcpy(n, rstubs, sizeof(RStub) * (u64)nrstubs);
    rstubs = n;
    caprstubs = cap;
  }
  int l = new_label();
  rstubs[nrstubs++] = (RStub){l, kind, line};
  return l;
}

// movzx r32, r8 (a REX prefix makes sil and dil the low bytes, not dh and bh)
static void movzx8(int r) {
  b1(0x40 | (r >> 3) << 2 | (r >> 3));
  b1(0x0F), b1(0xB6), b1(0xC0 | (r & 7) << 3 | (r & 7));
}

static void emit_code(int nkept, const int *kept) {
  for (int k = 0; k < nins; k++) {
    Ins *i = &ins[k];
    int d = i->d ? R(i->d) : 0, a = i->a ? R(i->a) : 0;
    switch (i->op) {
    case I_NOP: break;
    case I_LABEL: place(i->aux); break;
    case I_JMP: {
      int j = k + 1; // a jump to the label that follows is no jump
      while (j < nins && ins[j].op == I_LABEL && ins[j].aux != i->aux) j++;
      if (j < nins && ins[j].op == I_LABEL && ins[j].aux == i->aux) break;
      jmp(i->aux);
      break;
    }
    case I_JCC: jcc(i->cc, i->aux); break;
    case I_PANIC: {
      int l = stub_label((int)i->imm, i->aux);
      if (i->cc < 0) jmp(l);
      else jcc(i->cc, l);
      break;
    }
    case I_LI: mov_ri(d, (u64)i->imm); break;
    case I_MOV: mov_rr(d, a); break;
    case I_ALU: alu_rr(i->aux, d, a); break;
    case I_ALUI: alu_ri(i->aux, d, i->imm); break;
    case I_CMP: alu_rr(ALU_CMP, d, a); break;
    case I_CMPI: alu_ri(ALU_CMP, d, i->imm); break;
    case I_TEST: test_rr(d, d); break;
    case I_SETCC:
      b1(0x40 | (d >> 3)), b1(0x0F), b1(0x90 | i->cc), b1(0xC0 | (d & 7));
      movzx8(d);
      break;
    case I_CMOV: cmov(i->cc, d, a); break;
    case I_IMUL: ins_rr(1, 0x0F, 0xAF, d, a); break;
    case I_NOT: ins_rr(1, 0xF7, -1, 2, d); break;
    case I_SHI: shift_ri(i->w, i->aux, d, (int)i->imm); break;
    case I_SHCL: shift_cl(i->w, i->aux, d); break;
    case I_TRUNC:
      if (i->aux == 32) ins_rr(0, 0x89, -1, d, d);
      else if (i->aux == 16) ins_rr(0, 0x0F, 0xB7, d, d);
      else movzx8(d);
      break;
    case I_MULX: ins_rr(1, 0xF7, -1, 4, a); break;
    case I_DIVX: {
      int zero = 0;
      if (i->imm) {
        test_rr(a, a);
        zero = jcc8(CC_E);
      }
      ins_rr(1, 0xF7, -1, 6, a); // div
      if (i->aux) mov_rr(RAX, RDX);
      if (i->imm) {
        if (!i->aux) {
          int end = jmp8();
          patch8(zero);
          mov_ri(RAX, 0);
          patch8(end);
        } else {
          patch8(zero);
        }
      }
      break;
    }
    case I_LOAD:
      if (i->aux == 8) ins_mem(0, 0x0F, 0xB6, d, a, i->imm);
      else if (i->aux == 16) ins_mem(0, 0x0F, 0xB7, d, a, i->imm);
      else if (i->aux == 32) ins_mem(0, 0x8B, -1, d, a, i->imm);
      else mov_rm(d, a, i->imm);
      break;
    case I_STORE:
      if (i->aux == 8) {
        if (d >= 4 && d < 8 && a < 8) b1(0x40); // (with a REX prefix the low byte of rsi is sil, not dh)
        ins_mem(0, 0x88, -1, d, a, i->imm);
      } else if (i->aux == 16) {
        b1(0x66);
        ins_mem(0, 0x89, -1, d, a, i->imm);
      } else if (i->aux == 32) {
        ins_mem(0, 0x89, -1, d, a, i->imm);
      } else {
        mov_mr(a, i->imm, d);
      }
      break;
    case I_LDPARAM: mov_rm(d, RBP, 16 + 8 * i->imm); break;
    case I_SUBRSP: alu_ri(ALU_SUB, RSP, i->imm); break;
    case I_ADDRSP: alu_ri(ALU_ADD, RSP, i->imm); break;
    case I_STARG: mov_mr(RSP, i->imm, a); break;
    case I_STARGI: store_imm(RSP, i->imm, (u32)i->imm2); break;
    case I_CALL: call(i->aux); break;
    case I_GLOBAL: {
      mov_ri(RCX, (u64)i->imm);
      ins_mem(0, 0x80, -1, 7, RCX, 0); // cmp byte [rcx], 0
      b1(0);
      int ok = jcc8(CC_NE);
      call(global_labels[i->aux]);
      mov_ri(RCX, (u64)i->imm);
      patch8(ok);
      mov_rm(d, RCX, 8);
      break;
    }
    case I_SYSCALL: b1(0x0F), b1(0x05); break;
    case I_RDTSC:
      b1(0x0F), b1(0x31);
      shift_ri(1, 4, RDX, 32);
      alu_rr(ALU_OR, RAX, RDX);
      break;
    case I_PAUSE: b1(0xF3), b1(0x90); break;
    case I_RET:
      for (int j = 0; j < nkept; j++) mov_rm(kept[j], RBP, -8 * (i64)(j + 1));
      b1(0xC9), b1(0xC3); // leave; ret
      break;
    case I_SPLD: mov_rm(d, RBP, i->imm); break;
    case I_SPST: mov_mr(RBP, i->imm, d); break;
    default: fatal("internal: ra: cannot emit %d", i->op);
    }
  }
}

void ra_gen_func(Func *f) {
  cur_fn = f;
  nins = 0;
  nvregs = NPHYS;
  nrstubs = 0;
  rloop = NULL;
  var_reg = xalloc(sizeof(int) * (u64)(f->nvars + 1));
  var_mut = xalloc(sizeof(bool) * (u64)(f->nvars + 1));
  is_var_reg = NULL;
  cap_isvar = 0;
  mark_assigned(f->body);
  exit_label = new_label();
  ret_reg = has_value(f->ret) ? newv() : 0;
  // the parameters, from their slots
  int nparams = f->nparams;
  int *pregs = xalloc(sizeof(int) * (u64)(nparams + 1));
  for (int k = 0; k < nparams; k++) {
    int v = vreg_of(f->vars[k]);
    pregs[k] = v;
    if (!v) continue;
    Ins *i = emit(I_LDPARAM);
    i->d = v;
    i->imm = k;
  }
  int v = lower(f->body);
  if (ret_reg && v) e_mov(ret_reg, v);
  e_label(exit_label);
  if (ret_reg) e_mov(RAX, ret_reg);
  emit(I_RET)->aux = ret_reg != 0;

  // allocate: spill and rewrite until every register has a machine register
  nslots_ra = 0;
  int cap = 0;
  first_tmp = 1 << 30;
  spill_disp = NULL;
  param_of = NULL;
  for (int round = 0;; round++) {
    if (round > 20) fatal("internal: ra: allocation does not settle in %s", f->name);
    if (nvregs + 1 > cap) {
      int ncap = nvregs * 2 + 64;
      i64 *sd = xalloc(sizeof(i64) * (u64)ncap);
      int *po = xalloc(sizeof(int) * (u64)ncap);
      if (spill_disp) memcpy(sd, spill_disp, sizeof(i64) * (u64)cap), memcpy(po, param_of, sizeof(int) * (u64)cap);
      else for (int k = 0; k < nparams; k++) if (pregs[k]) po[pregs[k]] = k + 1;
      spill_disp = sd;
      param_of = po;
      cap = ncap;
    }
    iv = xalloc(sizeof(Interval) * (u64)(nvregs + 1));
    for (int k = 0; k < nvregs; k++) iv[k].hint = -1, iv[k].nospill = k >= first_tmp;
    liveness();
    if (scan()) break;
    if (first_tmp > nvregs) first_tmp = nvregs; // the temporaries a rewrite makes, from here on, must not spill
    rewrite_spills();
  }

  // callee-saved registers in use
  static const int keep[] = {RBX, R12, R13, R14, R15};
  int kept[5], nkept = 0;
  for (int k = 0; k < 5; k++) {
    bool used = false;
    for (int x = NPHYS; x < nvregs && !used; x++) used = iv[x].end >= 0 && iv[x].reg == keep[k];
    if (used) kept[nkept++] = keep[k];
  }
  // the kept registers take the first slots: shift the spill slots below them
  for (int k = 0; k < nins; k++)
    if ((ins[k].op == I_SPLD || ins[k].op == I_SPST) && ins[k].imm < 0) ins[k].imm -= 8 * nkept;
  u32 frame = (u32)(8 * (nslots_ra + nkept) + 15) & ~15u;

  b1(0x55); // push rbp
  mov_rr(RBP, RSP);
  if (frame) alu_ri(ALU_SUB, RSP, frame);
  for (int k = 0; k < nkept; k++) mov_mr(RBP, -8 * (i64)(k + 1), kept[k]);
  emit_code(nkept, kept);
  for (int k = 0; k < nrstubs; k++) {
    place(rstubs[k].label);
    push_imm((u32)rstubs[k].line);
    push_imm((u32)rstubs[k].kind);
    call(rt_label("Rt.panic"));
  }
}
