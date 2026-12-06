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
  chmod +x "$repo/build/ec2-$probe"
done
export PATH="$tmp/bin:$PATH" INSIDE_NETNS=1 DATA="$tmp/data" REPS=1
cd "$caller"
runner="$repo/deploy/ec2/step1-offline.sh"
OUT=results bash "$runner" > run.log 2>&1 || :
if [ ! -s results/results.txt ] || [ ! -f results/bench.log ]; then
  echo 'the caller’s results directory is missing the summary or benchmark log'
  exit 1
fi
echo 'shell checks passed'
