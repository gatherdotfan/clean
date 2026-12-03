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
#   deploy/ec2/step2-follow.sh stop       # 3. stop both (ctrl-c of `run` does too)
#   deploy/ec2/step2-follow.sh status     #    one line: running or not, slot, lag, egress
#
# It never votes and never leads a block: the executor is started without --identity (with it, the
# executor would make blocks in the slots the schedule gives that identity) and without --votes, no
# vote service is started, and the node gets no --tpu-port (it takes no transactions). The node's
# identity is a fresh key made on first use; it holds no stake and must never be a validator's key.
#
# Settings (environment): DATA (/var/lib/leansol), PORT (8001: gossip, shreds and repair; open it for
# UDP in the security group), WORKERS (8, processes the executor runs transactions on),
# EGRESS_CAP_GB (50), MAX_HOURS (12), DISK_MAX_PCT (90), EVERY (60 seconds between samples).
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
iface() { ip route show default | awk '{for (i = 1; i < NF; i++) if ($i == "dev") {print $(i + 1); exit}}'; }
txbytes() { awk -v d="$(iface):" '$1 == d {print $10}' /proc/net/dev; }
metric() { curl -s --max-time 3 "http://$METRICS/metrics" | awk -v m="$1" '$1 == m {print $2; exit}'; }

start_node() {  # start_node EXTRA_ARGS...: the node, in the background, its log in $RUN/node.log
  setsid "$BIN" --plain --identity "$IDENTITY" --port "$PORT" --metrics "$METRICS" "$@" \
    >> "$RUN/node.log" 2>&1 < /dev/null &
  echo $! > "$RUN/node.pid"
}

stop_one() {  # stop_one NAME: SIGTERM, then wait up to two minutes, then SIGKILL
  # (not SIGINT: a script's background jobs start with SIGINT ignored, and leansol does not handle
  # it, so it would never arrive. leansol handles no signal: SIGTERM ends it as ctrl-c would, and the
  # executor's state is the one it last saved, which it does every few minutes.)
  alive "$1" || return 0
  local pid _
  pid=$(cat "$RUN/$1.pid")
  kill -TERM "$pid"
  for _ in $(seq 1 120); do kill -0 "$pid" 2>/dev/null || break; sleep 1; done
  if kill -0 "$pid" 2>/dev/null; then say "$1 did not stop in 2 minutes: SIGKILL"; kill -KILL "$pid"; fi
}

stop_all() {
  stop_one replay
  stop_one node
  say "stopped. egress this run: $(( ($(txbytes) - $(cat "$RUN/tx0" 2>/dev/null || echo 0)) / 1000000 )) MB"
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
  [ -n "$(ls -A "$STATE" 2>/dev/null)" ] || { echo "step2: no state: run '$0 snapshot' first"; exit 1; }
  if alive node || alive replay; then echo "step2: already running ($0 status, $0 stop)"; exit 1; fi
  txbytes > "$RUN/tx0"
  date +%s > "$RUN/t0"
  say "run: node on UDP $PORT (gossip, shreds, repair), metrics $METRICS; executor with $WORKERS workers"
  start_node --tvu-port "$PORT" --state "$STATE" --spool "$SPOOL"
  sleep 20
  alive node || { say "the node exited at once: see $RUN/node.log"; exit 1; }
  # No --identity (it would lead blocks), no --votes, no --transactions.
  setsid "$BIN" replay --state "$STATE" --blocks "$SPOOL" --live --node "$METRICS" --workers "$WORKERS" \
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
  elif ! alive replay; then why="the executor exited (tail of replay.log)"
  elif ! alive node; then why="the node exited (tail of node.log)"
  elif [ "$egress" -gt $((EGRESS_CAP_GB * 1000)) ]; then why="egress passed $EGRESS_CAP_GB GB"
  elif [ "${disk:-0}" -ge "$DISK_MAX_PCT" ]; then why="disk at ${disk}%"
  elif [ "$hours" -ge "$MAX_HOURS" ]; then why="$MAX_HOURS hours have passed"
  fi
}

cmd_watch() {
  [ -f "$RUN/t0" ] || { echo "step2: nothing started"; exit 1; }
  trap 'say "interrupted: stopping"; stop_all; exit 0' INT TERM
  say "watching every ${EVERY}s; stops at: a final bank hash differing, either process exiting," \
    "egress over $EGRESS_CAP_GB GB, disk at $DISK_MAX_PCT%, $MAX_HOURS hours"
  while :; do
    sample
    if [ -n "$why" ]; then
      say "STOP: $why"
      stop_all
      tail -n 20 "$RUN/replay.log"
      exit 2
    fi
    sleep "$EVERY"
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
  stop) stop_all ;;
  status) cmd_status ;;
  *) sed -n '2,22p' "$0"; exit 1 ;;
esac
