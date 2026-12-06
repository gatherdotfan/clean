#!/bin/sh
# Exercise the inner offline runner with local stand-ins for the build and workloads.
set -eu
source_dir=$(cd "$(dirname "$0")/../deploy/ec2" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
repo="$tmp/checkout"
caller="$tmp/caller"
mkdir -p "$repo/deploy/ec2" "$repo/build" "$caller/results" "$tmp/bin" "$tmp/data"
cp "$source_dir/step1-offline.sh" "$repo/deploy/ec2/"
for cmd in make python3 lscpu nproc free lsblk; do
  printf '#!/bin/sh\nexit 0\n' > "$tmp/bin/$cmd"
done
printf '#!/bin/sh\necho "1: lo: <LOOPBACK>"\n' > "$tmp/bin/ip"
chmod +x "$tmp"/bin/*
for probe in cpu crypto snapload; do
  printf '#!/bin/sh\necho "existing probe"\n' > "$repo/build/ec2-$probe"
  if [ "$probe" = cpu ]; then
    echo 'exit "${CPU_STATUS:-0}"' >> "$repo/build/ec2-cpu"
  fi
  chmod +x "$repo/build/ec2-$probe"
done
mkdir -p "$repo/deploy/ec2/bench"
for probe in cpu crypto snapload; do
  echo 'def main : IO Unit := IO.println "current probe"' > "$repo/deploy/ec2/bench/$probe.lean"
done
cat > "$repo/build/leanc" <<'CMD'
#!/bin/sh
set -eu
while [ "$1" != -o ]; do shift; done
out=$2
echo "$out" >> build/compile.log
[ "$out" != "build/ec2-${FAIL_PROBE:-}" ] || exit 3
printf '#!/bin/sh\necho "current probe"\n' > "$out"
if [ "$out" = build/ec2-cpu ]; then
  echo 'exit "${CPU_STATUS:-0}"' >> "$out"
fi
chmod +x "$out"
CMD
chmod +x "$repo/build/leanc"
export PATH="$tmp/bin:$PATH" INSIDE_NETNS=1 DATA="$tmp/data" REPS=1
cd "$caller"
runner="$repo/deploy/ec2/step1-offline.sh"
mkdir "$tmp/failed-cpu"
if CPU_STATUS=7 OUT="$tmp/failed-cpu" bash "$runner" > failed-cpu.log 2>&1; then
  echo 'the runner exited successfully after the CPU probe exited 7'
  exit 1
fi
grep -Eq '^cpu +rc=7 ' "$tmp/failed-cpu/results.txt"
grep -Fxq 'steps failed: 1' "$tmp/failed-cpu/results.txt"
mkdir "$tmp/probes" "$tmp/failed-build"
OUT="$tmp/probes" bash "$runner" > probes.log 2>&1
if [ ! -f "$repo/build/compile.log" ] || ! grep -Fxq 'current probe' "$tmp/probes/crypto.log"; then
  echo 'the benchmark reused the previous crypto probe'
  exit 1
fi
for probe in cpu crypto snapload; do
  grep -Fxq "build/ec2-$probe" "$repo/build/compile.log"
done
if FAIL_PROBE=crypto OUT="$tmp/failed-build" bash "$runner" > failed-build.log 2>&1; then
  echo 'the benchmark accepted a failed probe build'
  exit 1
fi
test ! -e "$tmp/failed-build/crypto.log"
if ! grep -Eq '^build-crypto +rc=3 ' "$tmp/failed-build/results.txt" ||
   ! grep -Fxq 'steps failed: 1' "$tmp/failed-build/results.txt" ||
   ! grep -Eq '^bench +rc=0 ' "$tmp/failed-build/results.txt"; then
  cat "$tmp/failed-build/results.txt"
  echo 'a failed probe build must be counted and later steps must run'
  exit 1
fi
OUT=results bash "$runner" > run.log 2>&1 || :
if [ ! -s results/results.txt ] || [ ! -f results/bench.log ]; then
  echo 'the caller’s results directory is missing the summary or benchmark log'
  exit 1
fi
echo 'shell checks passed'
