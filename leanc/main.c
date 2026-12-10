// leanc driver: load modules, elaborate from `main`, emit an ELF executable.
#include "leanc.h"

bool opt_verbose;
Buf map_out;
const char *opt_map;
bool opt_regalloc;
int opt_ra_lo, opt_ra_hi = 1 << 30;
bool opt_ra_dump;
bool opt_ra_inline_eq;
bool opt_ra_inline_rt;
bool opt_ra_spill_weight;
bool opt_ra_holes;

static const char *include_dirs[32];
static int ninclude;

typedef struct Loaded {
  const char *name;
  struct Loaded *next;
} Loaded;
static Loaded *loaded;

static const char *dir_of(const char *path) {
  const char *slash = str_rchr(path, '/');
  return slash ? intern_n(path, (int)(slash - path)) : intern(".");
}

static void load_file(const char *path);

static void load_module(const char *name, const char *from) {
  for (Loaded *l = loaded; l; l = l->next)
    if (l->name == name) return;
  Loaded *l = xalloc(sizeof *l);
  l->name = name;
  l->next = loaded;
  loaded = l;
  Buf rel = {0};
  for (const char *s = name; *s; s++) buf_u8(&rel, *s == '.' ? '/' : (u8)*s);
  buf_str(&rel, ".lean");
  buf_u8(&rel, 0);
  for (int i = 0; i < ninclude; i++) {
    const char *path = fmt("%s/%s", include_dirs[i], rel.p);
    u64 len;
    char *src = plat_read_file(path, &len);
    if (src) {
      load_file(path);
      return;
    }
  }
  fatal("%s: cannot find module '%s' (searched %d include directories; add one with -I)", from, name, ninclude);
}

static void load_file(const char *path) {
  u64 len;
  char *src = plat_read_file(path, &len);
  if (!src) fatal("cannot read '%s'", path);
  Module m = parse_module(intern(path), src, len);
  for (int i = 0; i < m.nimports; i++) load_module(m.imports[i], path);
  elab_add_module(&m);
}

static const char *usage =
    "leanc - a zero-dependency Lean 4 (subset) to x86-64 Linux compiler\n"
    "\n"
    "usage: leanc [options] Main.lean\n"
    "  -o FILE   output executable (default: a.out)\n"
    "  -I DIR    add a module search directory (the runtime Rt.lean must be on it)\n"
    "  -v        print statistics\n"
    "  -m FILE   write the address of every function to FILE (for reading a profile)\n"
    "  --proven PREFIX    fail unless every runtime check in the functions so named is proven never to fire\n"
    "  --unproven PREFIX  list the checks in the functions so named that are not (\"\" for all)\n"
    "  --kernel PREFIX    fail unless every bounds check in the functions so named carries a proof (a[i], a[i]'h) for Lean's kernel\n"
    "  --whole            prove across functions too: what callers pass and what is returned (slower)\n"
    "  --keep-checks      emit the proven checks all the same: one that fires is a wrong proof\n"
    "  --regalloc         compile with the register-allocating backend (leanc/ra.c) what it supports\n"
    "  --regalloc-only LO:HI  ... only the functions at positions LO to HI-1 of the work list (to bisect)\n"
    "  --regalloc-inline-eq   ... and ByteArray == (Rt.baEq) inline: the same array, the sizes, 32 bytes\n"
    "  --regalloc-inline-rt   ... and Rt leaves' fast paths inline: Fast.push16/32/64, Array.replicate n 0\n"
    "  --regalloc-spill-weight  ... spilling what is used least per position (in loops, 8 times more per level)\n"
    "  --regalloc-holes       ... with intervals that have holes where the value is dead (implies --regalloc-spill-weight)\n";

static int real_main(int argc, char **argv) {
  const char *out = "a.out", *input = NULL;
  for (int i = 1; i < argc; i++) {
    const char *a = argv[i];
    if (a[0] == '-' && a[1] == 'o' && !a[2] && i + 1 < argc) out = argv[++i];
    else if (a[0] == '-' && a[1] == 'I' && !a[2] && i + 1 < argc) include_dirs[ninclude++] = intern(argv[++i]);
    else if (a[0] == '-' && a[1] == 'I' && a[2]) include_dirs[ninclude++] = intern(a + 2);
    else if (a[0] == '-' && a[1] == 'v' && !a[2]) opt_verbose = true;
    else if (a[0] == '-' && a[1] == 'm' && !a[2] && i + 1 < argc) opt_map = argv[++i];
    else if (intern(a) == intern("--unproven") && i + 1 < argc) opt_unproven = argv[++i];
    else if (intern(a) == intern("--proven") && i + 1 < argc && nopt_proven < 16) opt_proven[nopt_proven++] = argv[++i];
    else if (intern(a) == intern("--keep-checks")) opt_keep_checks = true;
    else if (intern(a) == intern("--kernel") && i + 1 < argc && nopt_kernel < 16) opt_kernel[nopt_kernel++] = argv[++i];
    else if (intern(a) == intern("--whole")) opt_whole = true;
    else if (intern(a) == intern("--regalloc")) opt_regalloc = true;
    else if (intern(a) == intern("--regalloc-dump")) opt_regalloc = opt_ra_dump = true;
    else if (intern(a) == intern("--regalloc-inline-eq")) opt_regalloc = opt_ra_inline_eq = true;
    else if (intern(a) == intern("--regalloc-inline-rt")) opt_regalloc = opt_ra_inline_rt = true;
    else if (intern(a) == intern("--regalloc-spill-weight")) opt_regalloc = opt_ra_spill_weight = true;
    else if (intern(a) == intern("--regalloc-holes")) opt_regalloc = opt_ra_spill_weight = opt_ra_holes = true;
    else if (intern(a) == intern("--regalloc-only") && i + 1 < argc) {
      const char *r = argv[++i];
      opt_regalloc = true;
      opt_ra_lo = opt_ra_hi = 0;
      while (*r >= '0' && *r <= '9') opt_ra_lo = opt_ra_lo * 10 + (*r++ - '0');
      if (*r++ != ':') fatal("--regalloc-only takes LO:HI");
      while (*r >= '0' && *r <= '9') opt_ra_hi = opt_ra_hi * 10 + (*r++ - '0');
      if (*r) fatal("--regalloc-only takes LO:HI");
    }
    else if (a[0] == '-') {
      plat_write(2, usage, strlen(usage));
      return 2;
    } else input = a;
    if (ninclude >= 30) fatal("too many -I directories");
  }
  if (!input) {
    plat_write(2, usage, strlen(usage));
    return 2;
  }
  types_init();
  elab_init();
  include_dirs[ninclude++] = dir_of(input);

  load_module(intern("Rt"), "leanc");
  load_file(input);
  lint_report();

  static const char *needed[] = {"Rt.alloc", "Rt.free", "Rt.panic", "Rt.panicMsg", "Rt.arrUnique", "Rt.baUnique",
                                 "Rt.objUnique", "Rt.arrNew", "Rt.arrPush", "Rt.baPush", "Rt.arrReplicate", NULL};
  for (int i = 0; needed[i]; i++) elab_require(needed[i]);
  Func *main_fn = elab_find_func("main");
  if (!main_fn) fatal("%s: no 'main' definition (expected `def main : IO Unit`)", input);
  elab_require("main");
  if (main_fn->nparams) fatal("%s: main must take no parameters (use Sys.args for the command line)", input);

  for (int i = 0; i < nwork; i++) elab_func(work[i]);
  elab_finish_decls();
  for (int i = 0; i < nwork; i++) live_func(work[i]->body, work[i]->vars, work[i]->nvars);
  for (int i = 0; i < ngwork; i++) live_func(gwork[i]->init, gwork[i]->vars, gwork[i]->nvars);

  prove_program();
  if (prove_missed) fatal("%d checks that had to be proven are not", prove_missed);

  Buf elf = {0};
  gen_program(main_fn, &elf);
  if (!plat_write_file(out, elf.p, elf.len, 0755)) fatal("cannot write '%s'", out);
  if (opt_map && !plat_write_file(opt_map, map_out.p, map_out.len, 0644)) fatal("cannot write '%s'", opt_map);
  if (opt_verbose) {
    Buf b = {0};
    buf_fmt(&b, "leanc: %s: %d functions, %d constants, %lu bytes\n", out, nwork, ngwork, elf.len);
    static const char *what[] = {"array accesses", "Nat operations", "Option.get!", "matches", "panic!"};
    for (int k = 0; k < 5; k++)
      buf_fmt(&b, "leanc: %s proven never to fail: %d of %d (by Lean's kernel: %d)\n", what[k], prove_done[k], prove_total[k], prove_kernel[k]);
    if (opt_regalloc) buf_fmt(&b, "leanc: register-allocating backend: %d functions, %d bytes of code\n", ra_funcs, ra_bytes);
    plat_write(2, b.p, b.len);
  }
  return 0;
}

#ifdef LEANC_HOSTED
int main(int argc, char **argv) { return real_main(argc, argv); }
#else
// No libc: the kernel jumps straight here with argc/argv on the stack.
__attribute__((used)) static void start_c(long *sp) { plat_exit(real_main((int)sp[0], (char **)(sp + 1))); }
__asm__(".globl _start\n_start:\n  xor %ebp, %ebp\n  mov %rsp, %rdi\n  and $-16, %rsp\n  call start_c\n");
#endif
