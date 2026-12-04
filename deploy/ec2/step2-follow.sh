#!/usr/bin/env bash
# ============================================================================================
#  STEP 2: FOLLOWS MAINNET. IT CONNECTS TO THE LIVE NETWORK.
#  DO NOT RUN until the no-live-network rule has been lifted, in writing, by the project owner.
#  It refuses to start unless LIVE_OK=the-user-lifted-the-no-live-network-rule is set.
#  Read deploy/ec2/step2.md first: the checklist, what to watch, the stop conditions.
# ============================================================================================
#
#   deploy/ec2/step2-follow.sh snapshot   # 1. a short node for gossip, find a snapshot, load it (~1.5 h)
#   deploy/ec2/step2-follow.sh run        # 2. start the node and the executor, then watch (foreground)
#   deploy/ec2/step2-follow.sh watch      #    watch again, after a disconnect
#   deploy/ec2/step2-follow.sh stop       # 3. stop the watcher and both (ctrl-c of `run` does too)
#   deploy/ec2/step2-follow.sh status     #    one line: running or not, slot, lag, egress
#
# It never votes and never leads a block: the executor is started without --identity (with it, the
# executor would make blocks in the slots the schedule gives that identity) and without --votes, no
# vote service is started, and the node gets no --tpu-port (it takes no transactions). The node's
# identity is a fresh key made on first use; it holds no stake and must never be a validator's key.
#
# Settings (environment): DATA (/var/lib/leansol), PORT (8001: gossip, shreds and repair; open it for
# UDP in the security group), WORKERS (8, processes the executor runs transactions on), FETCHERS
# (unset: the executor's own default of 24; processes fetching the blocks the node missed, which bound
# how fast it catches up: 96 kept the back-fill above mainnet's rate on 2026-12-04),
# EGRESS_CAP_GB (50), MAX_HOURS (12), DISK_MAX_PCT (90), EVERY (60 seconds between samples).
#
# One watcher at a time: `run` and `watch` record their own pid in $DATA/step2/watch.pid and refuse to
# start while another is alive. A watcher stops only the node and executor it found running when it
# started, never those of a later `run`, and `stop` ends the watcher first (at once: it does not wait
# out the sample interval), then anything still running.
set -uo pipefail

if [ "${LIVE_OK:-}" != the-user-lifted-the-no-live-network-rule ]; then
  echo "step2: refusing to run: this connects to mainnet, and the no-live-network rule is in force."
  echo "       Once the project owner lifts it: LIVE_OK=the-user-lifted-the-no-live-network-rule $0 $*"
  exit 1
fi

REPO=$(cd "$(dirname "$0")/../.." && pwd)
BIN="$REPO/build/leansol"
DATA=${DATA:-/var/lib/leansol}
PORT=${PORT:-8001}
WORKERS=${WORKERS:-8}
FETCHERS=${FETCHERS:-}
EGRESS_CAP_GB=${EGRESS_CAP_GB:-50}
MAX_HOURS=${MAX_HOURS:-12}
DISK_MAX_PCT=${DISK_MAX_PCT:-90}
EVERY=${EVERY:-60}
METRICS=127.0.0.1:9184
RUN="$DATA/step2"
STATE="$DATA/state"
SPOOL="$DATA/spool"
IDENTITY="$DATA/identity.key"
mkdir -p "$RUN"

[ "$(id -u)" != 0 ] || { echo "step2: run as the test user, not as root"; exit 1; }
[ -x "$BIN" ] || { echo "step2: build first (deploy/ec2/setup.sh)"; exit 1; }

say() { printf '%s %s\n' "$(date -u +%FT%TZ)" "$*" | tee -a "$RUN/watch.log"; }
alive() { [ -f "$RUN/$1.pid" ] && kill -0 "$(cat "$RUN/$1.pid")" 2>/dev/null; }
# The node and executor a watcher found when it started (empty outside a watcher): it judges and stops
# only these, so a watcher left over from an earlier run cannot touch a later one's processes.
OWN_NODE=""
OWN_REPLAY=""
running() { [ -n "$1" ] && kill -0 "$1" 2>/dev/null; }
alive_own() {  # alive_own NAME: the watcher's own process if there is one, else whatever NAME.pid names
  local own
  if [ "$1" = node ]; then own=$OWN_NODE; else own=$OWN_REPLAY; fi
  if [ -n "$own" ]; then running "$own"; else alive "$1"; fi
}
watcher_alive() {  # another watcher (`run` or `watch` of this script) is alive
  local pid
  [ -f "$RUN/watch.pid" ] || return 1
  pid=$(cat "$RUN/watch.pid")
  [ -n "$pid" ] && [ "$pid" != "$$" ] && kill -0 "$pid" 2>/dev/null \
    && tr '\0' ' ' < "/proc/$pid/cmdline" 2>/dev/null | grep -q 'step2-follow'
}
iface() { ip route show default | awk '{for (i = 1; i < NF; i++) if ($i == "dev") {print $(i + 1); exit}}'; }
txbytes() { awk -v d="$(iface):" '$1 == d {print $10}' /proc/net/dev; }
metric() { curl -s --max-time 3 "http://$METRICS/metrics" | awk -v m="$1" '$1 == m {print $2; exit}'; }

start_node() {  # start_node EXTRA_ARGS...: the node, in the background, its log in $RUN/node.log
  setsid "$BIN" --plain --identity "$IDENTITY" --port "$PORT" --metrics "$METRICS" "$@" \
    >> "$RUN/node.log" 2>&1 < /dev/null &
  echo $! > "$RUN/node.pid"
}

stop_pid() {  # stop_pid NAME PID: SIGTERM, then wait up to two minutes, then SIGKILL
  # (not SIGINT: a script's background jobs start with SIGINT ignored, so it would never arrive.
  # SIGTERM ends the node as ctrl-c would; the executor, `replay --live`, stops between blocks and
  # saves its state as of the last final block first, which can take a few seconds.)
  # Only if NAME.pid still names PID: a later `run` may have started another in its place.
  local pid=$2 _
  running "$pid" || return 0
  if [ "$(cat "$RUN/$1.pid" 2>/dev/null)" != "$pid" ]; then
    say "not stopping $1 $pid: $1.pid now names another process (a later run's)"
    return 0
  fi
  kill -TERM "$pid"
  for _ in $(seq 1 120); do kill -0 "$pid" 2>/dev/null || break; sleep 1; done
  if kill -0 "$pid" 2>/dev/null; then say "$1 did not stop in 2 minutes: SIGKILL"; kill -KILL "$pid"; fi
}

stop_one() {  # stop_one NAME: stop whatever NAME.pid names
  alive "$1" || return 0
  stop_pid "$1" "$(cat "$RUN/$1.pid")"
}

stop_all() {
  stop_one replay
  stop_one node
  say "stopped. egress this run: $(( ($(txbytes) - $(cat "$RUN/tx0" 2>/dev/null || echo 0)) / 1000000 )) MB"
}

stop_mine() {  # a watcher's stop: only the node and executor it started with
  stop_pid replay "$OWN_REPLAY"
  stop_pid node "$OWN_NODE"
  say "stopped. egress this run: $(( ($(txbytes) - $(cat "$RUN/tx0" 2>/dev/null || echo 0)) / 1000000 )) MB"
}

cmd_stop() {
  if watcher_alive; then
    local w _
    w=$(cat "$RUN/watch.pid")
    say "stop: ending watcher $w, which stops the node and executor it watches"
    kill -TERM "$w"
    # (it stops the executor and the node in turn, each allowed two minutes)
    for _ in $(seq 1 300); do kill -0 "$w" 2>/dev/null || break; sleep 1; done
    if kill -0 "$w" 2>/dev/null; then say "watcher $w did not end in 5 minutes"; fi
  fi
  if alive node || alive replay; then stop_all; fi
}

cmd_snapshot() {
  if [ -n "$(ls -A "$STATE" 2>/dev/null)" ]; then
    echo "step2: $STATE is not empty: a snapshot is loaded already (move it aside to load a newer one)"
    exit 1
  fi
  if alive node; then echo "step2: a node is running; stop it first"; exit 1; fi
  say "snapshot: a gossip-only node for 3 minutes, to learn who serves snapshots"
  start_node --duration 600
  sleep 180
  "$BIN" snapshot --find --nodes "$METRICS" | tee "$RUN/snapshot-find.txt"
  url=$(awk '$1 == "leansol" && $2 == "snapshot" && $3 == "--url" {print $4; exit}' "$RUN/snapshot-find.txt")
  if [ -z "$url" ]; then
    stop_one node
    echo "step2: no validator serves a snapshot just now (see $RUN/snapshot-find.txt); try again later"
    exit 1
  fi
  say "snapshot: loading $url (mainnet: ~127 GiB downloaded, a ~210 GiB store, ~1.5 h)"
  # The node stays up meanwhile, for the count of validators announcing it; it ends by itself.
  "$BIN" snapshot --url "$url" --accounts "$STATE" --workers 16 --nodes "$METRICS" 2>&1 | tee "$RUN/snapshot-load.txt"
  rc=${PIPESTATUS[0]}
  stop_one node
  say "snapshot: exit code $rc"
  exit "$rc"
}

cmd_run() {
  if watcher_alive; then echo "step2: a watcher is still running (pid $(cat "$RUN/watch.pid")): '$0 stop' first"; exit 1; fi
  [ -n "$(ls -A "$STATE" 2>/dev/null)" ] || { echo "step2: no state: run '$0 snapshot' first"; exit 1; }
  if alive node || alive replay; then echo "step2: already running ($0 status, $0 stop)"; exit 1; fi
  txbytes > "$RUN/tx0"
  date +%s > "$RUN/t0"
  say "run: node on UDP $PORT (gossip, shreds, repair), metrics $METRICS; executor with $WORKERS workers${FETCHERS:+, $FETCHERS fetchers}"
  start_node --tvu-port "$PORT" --state "$STATE" --spool "$SPOOL"
  sleep 20
  alive node || { say "the node exited at once: see $RUN/node.log"; exit 1; }
  # No --identity (it would lead blocks), no --votes, no --transactions.
  setsid "$BIN" replay --state "$STATE" --blocks "$SPOOL" --live --node "$METRICS" --workers "$WORKERS" ${FETCHERS:+--fetchers "$FETCHERS"} \
    >> "$RUN/replay.log" 2>&1 < /dev/null &
  echo $! > "$RUN/replay.pid"
  cmd_watch
}

sample() {  # one line of figures; sets $why when a stop condition holds
  local t0 tx0 now hours egress disk mem last lag ms tip bad verified invalid served
  t0=$(cat "$RUN/t0"); tx0=$(cat "$RUN/tx0"); now=$(date +%s)
  hours=$(( (now - t0) / 3600 ))
  egress=$(( ($(txbytes) - tx0) / 1000000 ))
  disk=$(df --output=pcent "$DATA" | tail -n 1 | tr -dc 0-9)
  mem=$(free -g | awk '/^Mem:/ {print $3 "/" $2 " GiB"}')
  last=$(grep -E '^slot [0-9]+: [0-9]+ blocks executed' "$RUN/replay.log" | tail -n 1)
  lag=$(printf '%s' "$last" | sed -nE 's/.* ([0-9]+) slots behind$/\1/p')
  ms=$(printf '%s' "$last" | sed -nE 's/.* ([0-9]+) ms a block .*/\1/p')
  tip=$(metric leansol_tip_slot); bad=$(metric leansol_signatures_bad_total)
  verified=$(metric leansol_blocks_verified_total); invalid=$(metric leansol_blocks_invalid_total)
  served=$(metric leansol_repairs_served_total)
  say "tip ${tip:-?} · executed to $(printf '%s' "$last" | sed -nE 's/^slot ([0-9]+):.*/\1/p') (${lag:-?} behind, ${ms:-?} ms a block)" \
    "· blocks verified ${verified:-?}, invalid ${invalid:-?}, bad signatures ${bad:-?}, repairs served ${served:-?}" \
    "· egress ${egress} MB · disk ${disk}% · memory $mem · load $(cut -d' ' -f1-3 /proc/loadavg)"
  why=""
  if grep -q 'the chain made final a block whose bank hash differs' "$RUN/replay.log"; then
    why="a final block's bank hash differs from ours (replay.log): a client bug to investigate"
  elif ! alive_own replay; then why="the executor exited (tail of replay.log)"
  elif ! alive_own node; then why="the node exited (tail of node.log)"
  elif [ "$egress" -gt $((EGRESS_CAP_GB * 1000)) ]; then why="egress passed $EGRESS_CAP_GB GB"
  elif [ "${disk:-0}" -ge "$DISK_MAX_PCT" ]; then why="disk at ${disk}%"
  elif [ "$hours" -ge "$MAX_HOURS" ]; then why="$MAX_HOURS hours have passed"
  fi
}

on_signal() {
  trap '' INT TERM  # once: a second signal must not start the stop over
  [ -n "${SLEEP_PID:-}" ] && kill "$SLEEP_PID" 2>/dev/null
  say "interrupted: stopping"
  stop_mine
  exit 0
}

cmd_watch() {
  [ -f "$RUN/t0" ] || { echo "step2: nothing started"; exit 1; }
  if watcher_alive; then echo "step2: another watcher is running (pid $(cat "$RUN/watch.pid")); '$0 stop' ends it"; exit 1; fi
  echo $$ > "$RUN/watch.pid"
  OWN_NODE=$(cat "$RUN/node.pid" 2>/dev/null)
  OWN_REPLAY=$(cat "$RUN/replay.pid" 2>/dev/null)
  running "$OWN_NODE" || OWN_NODE=""
  running "$OWN_REPLAY" || OWN_REPLAY=""
  [ -n "$OWN_NODE$OWN_REPLAY" ] || { echo "step2: neither the node nor the executor is running"; exit 1; }
  trap on_signal INT TERM
  say "watching every ${EVERY}s; stops at: a final bank hash differing, either process exiting," \
    "egress over $EGRESS_CAP_GB GB, disk at $DISK_MAX_PCT%, $MAX_HOURS hours"
  while :; do
    sample
    if [ -n "$why" ]; then
      say "STOP: $why"
      trap '' INT TERM
      stop_mine
      tail -n 20 "$RUN/replay.log"
      exit 2
    fi
    # (in the background, so that a TERM is acted on at once rather than when the sleep ends)
    sleep "$EVERY" &
    SLEEP_PID=$!
    wait "$SLEEP_PID"
    SLEEP_PID=""
  done
}

cmd_status() {
  if alive node; then n=running; else n=stopped; fi
  if alive replay; then r=running; else r=stopped; fi
  echo "node $n, executor $r"
  [ -f "$RUN/t0" ] && { sample; [ -z "$why" ] || echo "stop condition: $why"; }
}

case "${1:-}" in
  snapshot) cmd_snapshot ;;
  run) cmd_run ;;
  watch) cmd_watch ;;
  stop) cmd_stop ;;
  status) cmd_status ;;
  *) sed -n '2,29p' "$0"; exit 1 ;;
esac
