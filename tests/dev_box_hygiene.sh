#!/bin/sh
set -eu
report=$(cd "$(dirname "$0")/.." && pwd)/deploy/ec2/dev-box-hygiene.sh
[ -x "$report" ] || { echo 'missing dev-box hygiene report'; exit 1; }
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export HOME="$tmp/home" TZ=UTC LC_ALL=C GIT_CONFIG_NOSYSTEM=1
export GIT_AUTHOR_NAME=fixture GIT_COMMITTER_NAME=fixture
export GIT_AUTHOR_EMAIL=fixture@example.invalid GIT_COMMITTER_EMAIL=fixture@example.invalid
mkdir -p "$HOME/w" "$HOME/scratch"
# A scratch directory can live under a Git checkout without being a worktree.
git init -q -b main "$HOME"
repo="$tmp/source"
git init -q -b main "$repo"
git -C "$repo" commit -qm base --allow-empty
base=$(git -C "$repo" rev-parse HEAD)
git -C "$repo" worktree add -q -b landed "$HOME/w/landed work"
git -C "$HOME/w/landed work" commit -qm landed --allow-empty
landed=$(git -C "$HOME/w/landed work" rev-parse HEAD)
# The local main branch lags the locally recorded remote main.
git -C "$repo" update-ref refs/remotes/origin/main "$landed"
git -C "$repo" worktree add -q --detach "$HOME/w/detached" "$base"
git -C "$repo" worktree add -q -b pending "$HOME/w/pending" "$base"
git -C "$HOME/w/pending" commit -qm pending --allow-empty
pending=$(git -C "$HOME/w/pending" rev-parse HEAD)
# Each independent checkout has its own main, even under scratch.
git init -q -b main "$HOME/scratch/other"
git -C "$HOME/scratch/other" commit -qm independent --allow-empty
other=$(git -C "$HOME/scratch/other" rev-parse HEAD)
git init -q -b topic "$HOME/scratch/no-main"
git -C "$HOME/scratch/no-main" commit -qm topic --allow-empty
topic=$(git -C "$HOME/scratch/no-main" rev-parse HEAD)
# A shallow boundary can hide the path from the main tip back to HEAD.
shallow="$HOME/scratch/shallow"
git clone -q --depth=1 --no-single-branch "file://$repo" "$shallow"
git -C "$shallow" update-ref refs/remotes/origin/main "$landed"

plain="$HOME/scratch/raw data"
mkdir -p "$plain/nested"
truncate -s 256M "$plain/sparse"
dd if=/dev/zero of="$plain/nested/.sample" bs=4096 count=3 2>/dev/null
ln -s "$repo" "$plain/link"
touch -h -d '2020-01-01 UTC' "$plain/link" "$plain/sparse" "$plain/nested" "$plain"
touch -d '2021-02-03 04:05:06 UTC' "$plain/nested/.sample"
bytes=$(find "$plain" -printf '%b\n' | awk '{sum += $1 * 512} END {print sum}')
touch "$HOME/w/ordinary-file"
inventory() {
  find "$HOME" "$repo" -printf '%p\t%y\t%s\t%T@\n' | sort
}
inventory >"$tmp/before"
(cd / && "$report") >"$tmp/report"
inventory >"$tmp/after"
cmp "$tmp/before" "$tmp/after"
python3 - "$tmp/report" "$base" "$landed" "$pending" "$other" "$topic" "$bytes" <<'PY'
import csv
import sys

report, base, landed, pending, other, topic, size = sys.argv[1:]
with open(report) as f:
    rows = {r["path"]: r for r in csv.DictReader(f, delimiter="\t")}
expected = {
    "w/landed work": ("landed", landed, "origin/main", "yes"),
    "w/detached": ("(detached)", base, "origin/main", "yes"),
    "w/pending": ("pending", pending, "origin/main", "no"),
    "scratch/other": ("main", other, "main", "yes"),
    "scratch/no-main": ("topic", topic, "-", "unknown"),
    "scratch/shallow": ("main", base, "origin/main", "unknown"),
    "scratch/raw data": ("-", "-", "-", "-"),
}
assert rows.keys() == expected.keys(), rows.keys()
for path, fields in expected.items():
    r = rows[path]
    actual = tuple(r[key] for key in ("branch", "last_commit", "main_ref", "in_main"))
    assert actual == fields, (path, actual, fields)
r = rows["scratch/raw data"]
assert r["allocated_bytes"] == size, (r, size)
assert r["last_modified_utc"] == "2021-02-03T04:05:06Z", r
PY
