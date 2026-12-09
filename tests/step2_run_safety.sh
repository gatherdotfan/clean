#!/bin/sh
# step2 run, stopped and started again: what an earlier run left in replay.log does not stop this one, and a
# bank hash differing in this one still does.
set -eu
. "$(dirname "$0")/step2_fixture.sh"
export STUB_LOG="$tmp/calls"
real_sleep=$(command -v sleep)
export REAL_SLEEP="$real_sleep"
cat > "$tmp/bin/sleep" <<STUB
#!/bin/sh
# The startup wait, as long as STARTUP_WAIT says (0: none); the watcher's interval sleeps as asked.
case "\$1" in 20) exec $real_sleep "\${STARTUP_WAIT:-0}" ;; esac
exec $real_sleep "\$@"
STUB
# setsid: the node lives a while; the executor says it started and is matching (and, with NEW_MISMATCH, that a
# final block's bank hash differs), then lives three seconds
cat > "$tmp/bin/setsid" <<STUB
#!/bin/sh
if [ "\$2" = replay ]; then
  echo REPLAY >> "\$STUB_LOG"
  echo 'state        slot 100, bank hash 11111111111111111111111111111111'
  echo 'slot 110: 10 blocks executed, every bank hash matching · 30 ms a block · 0 slots behind'
  if [ -n "\${NEW_MISMATCH:-}" ]; then echo 'slot 111: the chain made final a block whose bank hash differs from ours'; fi
  exec $real_sleep 3
fi
echo NODE >> "\$STUB_LOG"
exec $real_sleep "\${NODE_LIFE:-8}"
STUB
printf '%s\n' '#!/bin/sh' 'echo "default via 127.0.0.1 dev lo"' > "$tmp/bin/ip"
printf '%s\n' '#!/bin/sh' 'exit 7' > "$tmp/bin/curl"
chmod +x "$tmp/bin/sleep" "$tmp/bin/setsid" "$tmp/bin/ip" "$tmp/bin/curl"
export ARCHIVE=0 EVERY=1
fresh() {
  rm -rf "$DATA/step2" "$DATA/state" "$DATA"/state-*
  mkdir -p "$DATA/step2" "$DATA/state"
  echo '{"slot":100}' > "$DATA/state/state.json"
  : > "$STUB_LOG"
}

# ---- Q006: an earlier run's differing bank hash, in the replay.log every run appends to, does not stop a run
# that matches; one in this run does
fresh
printf '%s\n' 'state        slot 90, bank hash 11111111111111111111111111111111' \
  'slot 95: the chain made final a block whose bank hash differs from ours' > "$DATA/step2/replay.log"
rc=0; "$step2" run > "$tmp/out" 2>&1 || rc=$?
grep -F 'STOP:' "$DATA/step2/watch.log" > "$tmp/stop" || true
grep -F 'STOP: the executor exited' "$tmp/stop" >/dev/null || { echo "Q006: a matching run stopped for: $(cat "$tmp/stop")"; exit 1; }
echo "ok    Q006: an earlier run's differing bank hash does not stop this run ($(cut -d' ' -f2- "$tmp/stop"))"
fresh
printf '%s\n' 'slot 95: the chain made final a block whose bank hash differs from ours' > "$DATA/step2/replay.log"
rc=0; NEW_MISMATCH=1 "$step2" run > "$tmp/out" 2>&1 || rc=$?
grep -F "STOP: a final block's bank hash differs" "$DATA/step2/watch.log" >/dev/null || { echo "Q006: this run's differing bank hash did not stop it"; cat "$DATA/step2/watch.log"; exit 1; }
echo "ok    Q006: this run's differing bank hash still stops it"

# ---- Q007: a signal while `run` waits for the node to start stops the node it started (and starts nothing more)
fresh
STARTUP_WAIT=30 NODE_LIFE=60 "$step2" run > "$tmp/out" 2>&1 &
runner=$!
for _ in $(seq 1 100); do
  if [ -s "$DATA/step2/node.pid" ] && grep -q NODE "$STUB_LOG"; then break; fi
  "$REAL_SLEEP" 0.1
done
node=$(cat "$DATA/step2/node.pid")
"$REAL_SLEEP" 0.5
kill -TERM "$runner"
wait "$runner" || true
if kill -0 "$node" 2>/dev/null; then echo "Q007: after the launcher's TERM the node is still running"; kill "$node"; exit 1; fi
if grep -q REPLAY "$STUB_LOG"; then echo "Q007: the executor was started after the TERM"; exit 1; fi
grep -F 'interrupted while starting' "$DATA/step2/watch.log" >/dev/null
echo "ok    Q007: a TERM during the startup wait stops the node, and nothing more starts"

# ---- Q010: copy-state after one that failed: the partial copy it left is replaced, not published with the new
# copy inside it
fresh
echo new > "$DATA/state/state.json"
mkdir -p "$DATA/state-pre.part"
echo stale > "$DATA/state-pre.part/state.json"
"$step2" copy-state pre > "$tmp/out" 2>&1 || { echo "Q010: copy-state failed"; cat "$tmp/out"; exit 1; }
[ "$(cat "$DATA/state-pre/state.json")" = new ] && [ ! -e "$DATA/state-pre/state" ] && [ ! -e "$DATA/state-pre.part" ] \
  || { echo "Q010: published $(cat "$DATA/state-pre/state.json"), nested: $(ls "$DATA/state-pre")"; exit 1; }
echo "ok    Q010: a leftover partial copy is removed first; the copy published is the state's"

# ---- Q047, Q048, Q049: the watcher's limits, sampled with readings given here. The hours by the clock since boot
# (a step of the wall clock moves nothing); the egress counted on one interface at a time (a route moved to another
# is counted on from its reading, not subtracted from the first's); and an egress or a disk use that cannot be read
# is said as ?, and stops the run at the third sample in a row
RUN="$tmp/limits" DATA="$tmp/limits" bash -c '
  set -u
  eval "$(sed -n "/^sample() {/,/^}/p; /^run_seconds() {/,/^}/p; /^egress_state() {/,/^}/p; /^egress_bytes() {/,/^}/p;
    /^egress_count() {/,/^}/p; /^run_log() {/,/^}/p; /^metric() {/p" "$1")"
  EGRESS_CAP_GB=50 MAX_HOURS=12 DISK_MAX_PCT=90 METRICS=unused OWN_NODE=1 OWN_REPLAY=1 EGRESS_UNREAD=0 DISK_UNREAD=0
  wall=100000 UP=5000 BOOT=B1 reading="eth0 1000000000" pct=10
  date() { if [ "${1:-}" = +%s ]; then echo "$wall"; else command date "$@"; fi; }
  uptime_s() { echo "$UP"; }
  boot_id() { echo "$BOOT"; }
  tx_reading() { [ -n "$reading" ] && echo "$reading"; }
  iface() { echo "${reading%% *}"; }
  df() { if [ -n "$pct" ]; then printf "Use%%\n%s%%\n" "$pct"; else return 1; fi; }
  curl() { return 7; }
  alive_own() { return 0; }
  say() { echo "$*" >> "$RUN/said"; }
  mkdir -p "$RUN"; : > "$RUN/replay.log"
  echo 100000 > "$RUN/t0"; echo "B1 5000" > "$RUN/t0-boot"; echo 1000000000 > "$RUN/tx0"; echo "eth0 1000000000 0" > "$RUN/egress"
  check() { sample; echo "$1: ${why:-go on}" >> "$RUN/results"; }
  wall=146800 UP=5001; check "the wall clock 13 h on, 1 s since the start"
  wall=100001 UP=$((5000 + 12 * 3600)); check "12 h since the start"
  BOOT=B2 wall=146800 UP=5001; check "another boot, the wall clock 13 h on"
  BOOT=B1 wall=100001
  reading="eth0 3000000000"; check "2 GB on eth0"
  reading="ens5 55000000000"; check "the route on ens5"
  reading="ens5 56000000000"; check "1 GB more on ens5"
  reading=""; check "no route"; check "no route"; check "no route"
  reading="ens5 56000000000"; check "the route back"
  pct=""; check "df failing"; check "df failing"; check "df failing"
  pct=95; check "disk at 95%"' _ "$step2"
cat > "$tmp/limits/want" <<'EOF2'
the wall clock 13 h on, 1 s since the start: go on
12 h since the start: 12 hours have passed
another boot, the wall clock 13 h on: 12 hours have passed
2 GB on eth0: go on
the route on ens5: go on
1 GB more on ens5: go on
no route: go on
no route: go on
no route: the bytes sent could not be read for 3 samples (no default route, or no count for its interface in /proc/net/dev): the egress cap cannot be kept
the route back: go on
df failing: go on
df failing: go on
df failing: the disk's use could not be read for 3 samples (df DATA): DISK_MAX_PCT cannot be kept
disk at 95%: disk at 95%
EOF2
sed "s|$tmp/limits|DATA|" "$tmp/limits/results" | diff -u "$tmp/limits/want" - || { echo "Q047-Q049: the limits"; cat "$tmp/limits/said"; exit 1; }
egress=$(sed -nE 's/.* · egress ([^ ]+) MB · disk ([^ ]+) · .*/\1 \2/p' "$tmp/limits/said" | paste -sd ' ' -)
[ "$egress" = "0 10% 0 10% 0 10% 2000 10% 2000 10% 3000 10% ? 10% ? 10% ? 10% 3000 10% 3000 ?% 3000 ?% 3000 ?% 3000 95%" ] \
  || { echo "Q047, Q048: egress and disk said: $egress"; exit 1; }
grep -F 'egress: the default route is on ens5 (was eth0)' "$tmp/limits/said" >/dev/null || { cat "$tmp/limits/said"; exit 1; }
echo "ok    Q047, Q048, Q049: the run's hours, its egress and its disk, each as can be told, or stopped for"

# ---- Q055: profile-at profiles the executor it waited on, or none: one that a later run's took the place of, its
# log reaching the slot, is not profiled
for replaced in yes no; do
  rm -rf "$tmp/pa"; mkdir -p "$tmp/pa"
  "$REAL_SLEEP" 30 & first=$!
  "$REAL_SLEEP" 30 & second=$!
  echo "$first" > "$tmp/pa/replay.pid"; echo 0 > "$tmp/pa/replay-log-start"; : > "$tmp/pa/replay.log"
  rc=0
  RUN="$tmp/pa" SECOND=$second REPLACED=$replaced bash -c '
    set -u
    eval "$(sed -n "/^cmd_profile_at() {/,/^}/p; /^executed_slot() {/,/^}/p; /^run_log() {/,/^}/p; /^proc_start() {/,/^}/p" "$1")"
    running() { kill -0 "$1" 2>/dev/null; }
    alive() { kill -0 "$(cat "$RUN/replay.pid")" 2>/dev/null; }
    say() { echo "$*" >> "$RUN/said"; }
    cmd_profile() { echo "profiled pid $2" >> "$RUN/said"; }
    sleep() {
      if [ "$REPLACED" = yes ]; then
        echo "$SECOND" > "$RUN/replay.pid"; wc -c < "$RUN/replay.log" > "$RUN/replay-log-start"
      fi
      echo "slot 1000: 20 blocks executed" >> "$RUN/replay.log"
    }
    cmd_profile_at 1000 2' _ "$step2" || rc=$?
  kill "$first" "$second" 2>/dev/null || true
  case $replaced in
    yes) [ "$rc" = 1 ] && grep -F "the executor (pid $first) stopped or was replaced before slot 1000" "$tmp/pa/said" >/dev/null &&
           ! grep -F profiled "$tmp/pa/said" >/dev/null || { echo "Q055: replaced: $rc"; cat "$tmp/pa/said"; exit 1; } ;;
    no) [ "$rc" = 0 ] && grep -Fx "profiled pid $first" "$tmp/pa/said" >/dev/null || { echo "Q055: $rc"; cat "$tmp/pa/said"; exit 1; } ;;
  esac
done
echo "ok    Q055: profile-at profiles the executor it waited on, not a later run's"
echo 'shell checks passed'
