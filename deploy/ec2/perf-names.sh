#!/bin/sh
# Names the samples of a perf profile of leansol (or any program leanc built) by function.
#
#   deploy/ec2/perf-names.sh PERF.data MAP [FUNCTION...]
#
# MAP is the one leanc writes with -m for the very binary profiled: build the same sources with
#   build/leanc -v --whole --proven "" --kernel "" -I rt -I lib -I client -m MAP -o /tmp/check client/Main.lean
# and check `cmp /tmp/check build/leansol`. Prints each function's share of the samples (where the samples
# were, not counting what it called), then, for each FUNCTION given, the first callers outside the runtime
# (Rt.*, drops) by share of FUNCTION's samples: that needs a profile recorded with -g.
#
# Two things about the map, which a lookup must allow for (looking an address up in the map as written named
# Bls12381.fmul "Aes.encrypt", and the compiler's drop code "(constant ...)", in the profiles of run 4):
# - it is not in address order: the functions emitted after the constants (marked @[inline] but still called
#   somewhere) are listed among the others, so a search that takes it as sorted goes wrong around them. It is
#   sorted here first.
# - the code that frees objects (one routine per type, emitted last) has no line of its own: it would count as
#   the function before it. Here it is named "(drops)".
set -eu
[ $# -ge 2 ] || { echo "usage: $0 PERF.data MAP [FUNCTION...]"; exit 2; }
data=$1 map=$2
shift 2
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
LC_ALL=C sort "$map" > "$tmp/map"
# (the last line before "(end)" is the last function emitted; the drop code follows it)
last=$(grep -v ' (end)$' "$tmp/map" | tail -n 1 | cut -d' ' -f1)
awk -v last="$last" '$1 == last { print $1, "(drops)"; next } { print }' "$tmp/map" > "$tmp/named"
perf script -f -i "$data" -F ip 2>/dev/null > "$tmp/stacks"
awk -v FUNCS="$*" '
NR == FNR { a[NR] = strtonum("0x" $1); n[NR] = $2; c = NR; next }
function nm(v,  lo, hi, m, f) {
  if (v >= 0x8000000000000000) return "(kernel)"
  if (v < 0x400000) v += 0x400000
  lo = 1; hi = c; f = "?"
  while (lo <= hi) { m = int((lo + hi) / 2); if (a[m] <= v) { f = n[m]; lo = m + 1 } else hi = m - 1 }
  return f
}
BEGIN { nf = split(FUNCS, F, " ") }
/^[ \t]*$/ {
  if (k > 0) {
    tot++; self[fr[1]]++
    for (i = 1; i <= nf; i++) if (fr[1] == F[i]) {
      j = 2
      while (j <= k && (fr[j] ~ /^Rt\./ || fr[j] == "(drops)" || fr[j] == F[i])) j++
      key = F[i] " <- " (j <= k ? fr[j] : "?") " <- " (j + 1 <= k ? fr[j + 1] : "?")
      cnt[key]++; fc[F[i]]++
    }
  }
  k = 0; next
}
{ k++; fr[k] = nm(strtonum("0x" $1)) }
END {
  if (k > 0) { tot++; self[fr[1]]++ }
  print "samples " tot
  for (x in self) printf "S %6.2f%%  %s\n", 100 * self[x] / tot, x
  for (x in cnt) { split(x, p, " <- "); printf "C %s %6.2f%% of it  %s\n", p[1], 100 * cnt[x] / fc[p[1]], x }
}' "$tmp/named" "$tmp/stacks" > "$tmp/out"
grep '^samples' "$tmp/out"
grep '^S' "$tmp/out" | cut -c3- | sort -rn | head -n 40
for f in "$@"; do
  echo
  echo "callers of $f:"
  grep "^C $f " "$tmp/out" | sed "s/^C $f //" | sort -rn | head -n 15
done
