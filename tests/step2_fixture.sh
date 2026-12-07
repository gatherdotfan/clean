# Source from a step2 shell test. The script runs in a temporary tree with a
# stub client. Commands that could start a process or contact a service are stubbed.
repo=$(cd "$(dirname "$0")/.." && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
tree="$tmp/repo"
export DATA="$tmp/data with spaces"
mkdir -p "$tree/deploy/ec2" "$tree/build" "$DATA/step2" "$tmp/bin"
step2="$tree/deploy/ec2/step2-follow.sh"
cp "$repo/deploy/ec2/step2-follow.sh" "$step2"
cp "$repo/deploy/ec2/blocks-check.py" "$tree/deploy/ec2/blocks-check.py"
for cmd in leansol setsid curl aws perf; do
  printf '%s\n' '#!/bin/sh' 'echo "unexpected fixture command: $0 $*" >&2; exit 99' > "$tmp/bin/$cmd"
done
cp "$tmp/bin/leansol" "$tree/build/leansol"
printf '%s\n' '#!/bin/sh' 'echo 1000' > "$tmp/bin/id"
chmod +x "$tmp/bin/"* "$tree/build/leansol"
export PATH="$tmp/bin:$PATH" LIVE_OK=the-user-lifted-the-no-live-network-rule
