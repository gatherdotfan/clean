// What gen.c shares with the register-allocating backend (ra.c, `leanc --regalloc`): the machine-code buffer,
// labels and their fixups, and the instruction encoders. gen.c's own output does not depend on ra.c.
#ifndef LEANC_GEN_H
#define LEANC_GEN_H
#include "leanc.h"

enum { RAX, RCX, RDX, RBX, RSP, RBP, RSI, RDI, R8, R9, R10, R11, R12, R13, R14, R15 };
enum { CC_O, CC_NO, CC_B, CC_AE, CC_E, CC_NE, CC_BE, CC_A };
enum { ALU_ADD, ALU_OR, ALU_ADC, ALU_SBB, ALU_AND, ALU_SUB, ALU_XOR, ALU_CMP };
enum { PANIC_BOUNDS = 1, PANIC_NAT_OVERFLOW, PANIC_MATCH, PANIC_OPTION, PANIC_SHIFT, PANIC_PROOF = 8 };

extern Buf code;
extern int *global_labels;

int new_label(void);
void place(int l);
void fix(int label);
void b1(int a);
void ins_mem(int w, int op0, int op1, int reg, int base, i64 disp);
void ins_rr(int w, int op0, int op1, int reg, int rm);
void ins_idx(int w, int op0, int op1, int reg, int base, int index, int scale, int disp);
void mov_rm(int reg, int base, i64 disp);
void mov_mr(int base, i64 disp, int reg);
void mov_rr(int dst, int src);
void mov_ri(int reg, u64 imm);
void store_imm(int base, i64 disp, u32 imm);
void push_r(int reg);
void pop_r(int reg);
void push_imm(u32 imm);
void alu_rr(int op, int dst, int src);
void alu_rm(int op, int reg, int base, i64 disp);
void alu_ri(int op, int reg, i64 imm);
void test_rr(int a, int b);
void shift_ri(int w, int kind, int reg, int n);
void shift_cl(int w, int kind, int reg);
void setcc_movzx(int cc);
void cmov(int cc, int dst, int src);
void jmp(int label);
void jcc(int cc, int label);
void call(int label);
int jcc8(int cc);
int jmp8(void);
void patch8(int at);
void inc_mem(int base);
void dec_mem(int base);
void cmp_mem_imm8(int base, i64 disp, int imm);
int fn_label(Func *f);
int rt_label(const char *name);
u64 global_addr(Global *g);
bool emits_check(Expr *e);

u64 str_addr(int id);
u64 tag_addr(int tag);
int drop_label(Type *t);
u64 free_list(u32 size); // the head of the allocator's free list for blocks of this size
#define SMALL_MOST 1024u // the largest request with a free list of its own
void emit_blob(int which);

// ra.c: whether it compiles this function, and its code for it (the same calling convention as gen.c's)
bool ra_supports(Func *f);
void ra_gen_func(Func *f);
extern int ra_funcs, ra_bytes; // how many functions it compiled, and how many bytes of code that was

#endif
