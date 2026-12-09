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
echo 'shell checks passed'
