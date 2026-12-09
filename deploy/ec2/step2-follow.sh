#!/usr/bin/env bash
# ============================================================================================
#  STEP 2: FOLLOWS MAINNET. IT CONNECTS TO THE LIVE NETWORK.
#  DO NOT RUN until the no-live-network rule has been lifted, in writing, by the project owner.
#  It refuses to start unless LIVE_OK=the-user-lifted-the-no-live-network-rule is set.
#  Read deploy/ec2/step2.md first: the checklist, what to watch, the stop conditions.
# ============================================================================================
#
#   deploy/ec2/step2-follow.sh snapshot   # 1. a short node for gossip, find a snapshot, load it (~1.5 h),
#                                         #    then the newest incremental snapshot on it (minutes)
#   deploy/ec2/step2-follow.sh run        # 2. start the node and the executor, then watch (foreground)
#   deploy/ec2/step2-follow.sh watch      #    watch again, after a disconnect
#   deploy/ec2/step2-follow.sh stop       # 3. stop the watcher and both (ctrl-c of `run` does too)
#   deploy/ec2/step2-follow.sh status     #    one line: running or not, slot, lag, egress; and the machine's
#   deploy/ec2/step2-follow.sh profile [S] #    S seconds (60) of CPU profile of the executor and its busiest worker
#   deploy/ec2/step2-follow.sh profile-at SLOT [S]  # the same, S seconds (300), once the executor passes SLOT
#   deploy/ec2/step2-follow.sh copy-state NAME      # after `stop`: a copy of the saved state, $DATA/state-NAME
#   deploy/ec2/step2-follow.sh upload s3://B/P      # after `stop`: $DATA/step2, the state copies and the files
#                                                   #    an epoch's turn leaves, to S3 (needs the AWS CLI and a role)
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
# TIMING (1: the executor's --timing, two lines a block on where its time went, among them whether the
# footer was worked out while the transactions ran; 0: without them), EGRESS_CAP_GB (50), MAX_HOURS (12),
# DISK_MAX_PCT (90), EVERY (60 seconds between samples), ARCHIVE (1: every block of the run kept in
# $DATA/step2/blocks: the executor moves there each block a save passes (`replay --keep-blocks`), rather
# than delete it, and the blocks still in the spool are hard-linked there each sample and before an upload,
# which checks that every block executed is there (deploy/ec2/blocks-check.py); 0: not),
# INCR_COPY_EVERY (600: during the full load, seconds between copies kept of the newest incremental on it),
# REPLAY_FLAGS (empty: more of the executor's flags, appended to its command line, e.g. "--worker-spin-us 0
# --blake3 native --store-hints"; not those this script sets itself: WORKERS, FETCHERS, TIMING and ARCHIVE are
# for those), SNAPSHOT_FLAGS (empty: more flags for every snapshot load, the full one and each incremental,
# e.g. "--zstd libzstd --decoders 16"; a --workers there replaces the full load's 16, and an incremental takes
# the store's shards whatever it says). Each is split at whitespace, line breaks too, into words, one argument
# each, and nothing more: no quoting is undone and nothing is expanded, so a value cannot hold a space (none of
# those used does; a path given there must have none), and one holding a quote, a backslash, a $ or a backtick,
# which would mean shell parsing was expected, is refused. Both are said in watch.log and written to
# $DATA/step2/replay-flags and snapshot-flags, so that the run's record shows what it ran with.
#
# One watcher at a time: `run` and `watch` record their own pid in $DATA/step2/watch.pid and refuse to
# start while another is alive. A watcher stops only the node and executor it found running when it
# started, never those of a later `run`, and `stop` ends the watcher first (at once: it does not wait
# out the sample interval), then anything still running.
#
# Each sample the watcher also writes where the machine's time goes, in $DATA/step2: disk.log (per device
# of the data disk, a RAID's members included: reads a second, kB read, ms a read, % busy, as iostat -x),
# vm.log (major page faults a second, kB paged in, swap, CPU split, as vmstat), procs.log (the executor's
# main process, each worker and fetcher: % CPU, major faults a second, % of the time waiting on disk and
# waiting for a CPU, the memory each holds of its own, of files mapped and shared, and its own shared out
# among the processes that hold it: Pss_Anon), and machine.last, their
# summary, which `status` prints. `profile` records with perf (perf.data files in $DATA/step2/perf, which
# are kept: remove them when done) and writes the top of the report to $DATA/step2/profile-TIME.txt.
# Neither stops or changes what runs.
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
TIMING=${TIMING:-1}
ARCHIVE=${ARCHIVE:-1}
EGRESS_CAP_GB=${EGRESS_CAP_GB:-50}
MAX_HOURS=${MAX_HOURS:-12}
DISK_MAX_PCT=${DISK_MAX_PCT:-90}
EVERY=${EVERY:-60}
INCR_COPY_EVERY=${INCR_COPY_EVERY:-600}
REPLAY_FLAGS=${REPLAY_FLAGS:-}
SNAPSHOT_FLAGS=${SNAPSHOT_FLAGS:-}
# (every line: `read -a` alone would take the first line's words and drop the rest unchecked)
read -r -d '' -a replay_flags <<< "$REPLAY_FLAGS"
read -r -d '' -a snapshot_flags <<< "$SNAPSHOT_FLAGS"
METRICS=127.0.0.1:9184
RUN="$DATA/step2"
STATE="$DATA/state"
SPOOL="$DATA/spool"
BLOCKS_KEPT="$RUN/blocks"  # (with ARCHIVE=1: every block of the run, kept: `replay --keep-blocks`, keep_blocks)
IDENTITY="$DATA/identity.key"
mkdir -p "$RUN" || { echo "step2: cannot make $RUN"; exit 1; }

[ "$(id -u)" != 0 ] || { echo "step2: run as the test user, not as root"; exit 1; }
[ -x "$BIN" ] || { echo "step2: build first (deploy/ec2/setup.sh)"; exit 1; }

say() { printf '%s %s\n' "$(date -u +%FT%TZ)" "$*" | tee -a "$RUN/watch.log"; }
alive() { [ -f "$RUN/$1.pid" ] && kill -0 "$(cat "$RUN/$1.pid")" 2>/dev/null; }
# The node and executor a watcher found when it started (empty outside a watcher): it judges and stops
# only these, so a watcher left over from an earlier run cannot touch a later one's processes.
OWN_NODE=""
OWN_REPLAY=""
# (the watcher's samples in a row without a reading of the egress, of the disk: `sample`)
EGRESS_UNREAD=0
DISK_UNREAD=0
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
tx_reading() {  # "IFACE BYTES": the default route's interface and the bytes it has sent; fails if either cannot be read
  local i b
  i=$(iface)
  [ -n "$i" ] || return 1
  b=$(awk -v d="$i:" '$1 == d {print $10}' /proc/net/dev)
  case "$b" in ''|*[!0-9]*) return 1 ;; esac
  echo "$i $b"
}
metric() { awk -v m="$2" '$1 == m {print $2; exit}' "$1"; }

# ---- Egress: the bytes the default route's interface sent since `run` started. Each interface counts its own,
# from when it came up, so only two readings of the same interface, the second not below the first, are
# subtracted: when the route moves to another interface, or its counter starts again, counting goes on from
# the new reading (what was sent since the sample before is not counted, and the watcher says so).
# $RUN/egress holds the last reading counted and the bytes counted up to it: "IFACE BYTES SENT".
egress_state() {  # $RUN/egress; for a run started without one, its tx0 on the interface of the default route now
  local i
  if [ -s "$RUN/egress" ]; then cat "$RUN/egress"; return; fi
  i=$(iface)
  [ -n "$i" ] && [ -s "$RUN/tx0" ] && echo "$i $(cat "$RUN/tx0") 0"
}
egress_bytes() {  # the bytes sent this run, as of now (changes nothing); fails if they cannot be told now
  local was_i was_b sent now
  read -r was_i was_b sent <<< "$(egress_state)"
  case "$was_b$sent" in ''|*[!0-9]*) return 1 ;; esac
  now=$(tx_reading) || return 1
  [ "${now% *}" = "$was_i" ] && [ "${now#* }" -ge "$was_b" ] || return 1
  echo $((sent + ${now#* } - was_b))
}
egress_count() {  # the watcher's: egress_bytes, with $RUN/egress moved on to the reading now
  local was_i was_b sent now
  read -r was_i was_b sent <<< "$(egress_state)"
  case "$was_b$sent" in ''|*[!0-9]*) return 1 ;; esac
  now=$(tx_reading) || return 1
  if [ "${now% *}" = "$was_i" ] && [ "${now#* }" -ge "$was_b" ]; then
    sent=$((sent + ${now#* } - was_b))
  else
    say "egress: the default route is on ${now% *} (was $was_i), or its counter started again: counted on from here" \
      "(what was sent since the last sample is not counted)" >&2
  fi
  printf '%s %s\n' "$now" "$sent" > "$RUN/egress.tmp" && mv -f "$RUN/egress.tmp" "$RUN/egress" || return 1
  echo "$sent"
}
egress_said() {  # MB, or ? (for the stop lines)
  local b
  if b=$(egress_bytes); then echo "$((b / 1000000))"; else echo "?"; fi
}

# ---- The time since `run` started, for MAX_HOURS: by the clock since boot (/proc/uptime), which a correction of
# the wall clock does not move ($RUN/t0-boot: the boot's id and that clock's seconds at the start). By the wall
# clock ($RUN/t0) only for a run started without t0-boot, or on another boot.
boot_id() { cat /proc/sys/kernel/random/boot_id 2>/dev/null; }
uptime_s() {  # whole seconds since boot
  local u
  u=$(cut -d' ' -f1 /proc/uptime 2>/dev/null) || return 1
  u=${u%%.*}
  case "$u" in ''|*[!0-9]*) return 1 ;; esac
  echo "$u"
}
run_seconds() {
  local boot up now
  if read -r boot up 2>/dev/null < "$RUN/t0-boot" && [ -n "$boot" ] && [ "$boot" = "$(boot_id)" ] \
      && now=$(uptime_s); then
    echo $((now - up))
  else
    echo $(($(date +%s) - $(cat "$RUN/t0")))
  fi
}

# ---- Machine samples: where the executor's time goes (disk, page faults, CPU), each minute the watcher
# samples, into disk.log, vm.log and procs.log, with the latest summed up in machine.last. Only counters
# under /proc are read, as iostat -x, vmstat and top compute theirs, as differences between two samples.
CLK_TCK=$(getconf CLK_TCK 2>/dev/null || echo 100)
data_devices() {  # the device $DATA is on and, for a RAID, its members (names as in /proc/diskstats)
  local src dev
  src=$(findmnt -no SOURCE --target "$DATA" 2>/dev/null) || return 0
  dev=${src##*/}
  printf '%s\n' "$dev"
  if [ -d "/sys/block/$dev/slaves" ]; then ls "/sys/block/$dev/slaves"; fi
}
children_by_start() {  # children_by_start PID: its children, oldest first (the order the executor forked them)
  local c
  for c in $(pgrep -P "$1"); do
    awk -v p="$c" '{sub(/^.*\) /, ""); split($0, f, " "); print f[20], p}' "/proc/$c/stat" 2>/dev/null
  done | sort -k1,1n -k2,2n | awk '{print $2}'
}
child_roles() {  # child_roles PID: "CHILD ROLE" for each process the executor PID started that runs now
  # (replay writes down each one it starts and stays, as it starts it, in $STATE/replay/children, under a first
  # line "main PID": s0... the signature checkers, w0... the workers, hash the one hashing accounts aside, prover
  # the one checking certificates, f0... the fetchers. A list another executor wrote is not this one's: then, as
  # for an executor built before it wrote one, each child by start, c0..., its role unknown. The processes it
  # starts for a while only, to read ahead or warm the cache, are not on the list.)
  local list="$STATE/replay/children" kids p i=0
  if [ "$(head -n 1 "$list" 2>/dev/null)" = "main $1" ]; then
    kids=" $(pgrep -P "$1" | tr '\n' ' ')"
    awk -v kids="$kids" 'NR > 1 && NF == 2 && index(kids, " " $1 " ") {print $1, $2}' "$list"
    return
  fi
  for p in $(children_by_start "$1"); do
    echo "$p c$i"
    i=$((i + 1))
  done
}
proc_start() {  # proc_start PID: when it started (ticks since boot): with the pid, which process it is
  awk '{sub(/^.*\) /, ""); split($0, f, " "); print f[20]}' "/proc/$1/stat" 2>/dev/null
}
proc_raw() {  # proc_raw ROLE PID: "P ROLE PID majflt utime stime blkio-ticks run-ns wait-ns rss-anon-kB rss-file-kB rss-shmem-kB pss-anon-kB"
  # (/proc/PID/stat fields 12, 14, 15 and 42, the last being the time waiting on block I/O, page-fault
  # reads included, counted only with kernel.task_delayacct = 1; /proc/PID/schedstat: on the CPU, waiting
  # for one; /proc/PID/status: the memory resident, its own (RssAnon), of files mapped (RssFile: for
  # the executor, mostly the store's pages) and of shared memory (RssShmem: mapped shared, as the rings
  # between the executor and its workers); /proc/PID/smaps_rollup: its own memory shared out (Pss_Anon:
  # a page still shared since a fork counted in equal parts to each process that holds it), so that the
  # processes' figures add up)
  awk -v role="$1" -v pid="$2" 'FILENAME ~ /\/stat$/ {sub(/^.*\) /, ""); split($0, f, " "); m = f[10]; u = f[12]; s = f[13]; b = f[40]; next}
    FILENAME ~ /schedstat$/ {r = $1; w = $2; next}
    $1 == "RssAnon:" {ra = $2}
    $1 == "RssFile:" {rf = $2}
    $1 == "RssShmem:" {rs = $2}
    $1 == "Pss_Anon:" {pa = $2}
    END {if (m != "") print "P", role, pid, m, u, s, b + 0, r + 0, w + 0, ra + 0, rf + 0, rs + 0, pa + 0}' \
    "/proc/$2/stat" "/proc/$2/schedstat" "/proc/$2/status" "/proc/$2/smaps_rollup" 2>/dev/null
}
machine_raw() {  # the counters a machine sample compares, as of now
  local d p role
  printf 'T %s\n' "$(cut -d' ' -f1 /proc/uptime)"
  for d in $DEVICES; do
    awk -v d="$d" '$3 == d {printf "D"; for (i = 3; i <= 14; i++) printf " %s", $i; print ""}' /proc/diskstats
  done
  awk '$1 == "pgmajfault" || $1 == "pgpgin" || $1 == "pswpin" || $1 == "pswpout" {print "V", $1, $2}' /proc/vmstat
  awk '$1 == "cpu" {print "C", $2, $3, $4, $5, $6, $7, $8, $9}' /proc/stat
  if running "$OWN_REPLAY"; then
    proc_raw main "$OWN_REPLAY"
    while read -r p role; do
      proc_raw "$role" "$p"
    done < <(child_roles "$OWN_REPLAY")
  fi
}
machine_sample() {  # one machine sample: the change since the last one, appended to the logs
  local now=$RUN/machine.now
  machine_raw > "$now"
  if [ -s "$RUN/machine.prev" ]; then
    [ -f "$RUN/disk.log" ] || echo "time device r/s rkB/s r_await_ms w/s wkB/s w_await_ms aqu %util" > "$RUN/disk.log"
    [ -f "$RUN/vm.log" ] || echo "time majflt/s pgpgin_kB/s swapin/s swapout/s %user %sys %iowait %idle %steal" > "$RUN/vm.log"
    [ -f "$RUN/procs.log" ] || echo "time role pid %cpu majflt/s %io_wait %runq_wait rss_own_MB rss_files_MB rss_shmem_MB pss_own_MB" > "$RUN/procs.log"
    awk -v t="$(date -u +%FT%TZ)" -v hz="$CLK_TCK" -v disk="$RUN/disk.log" -v vm="$RUN/vm.log" \
        -v procs="$RUN/procs.log" -v last="$RUN/machine.last" '
      function key() { if ($1 == "D" || $1 == "V") return $1 " " $2; if ($1 == "P") return "P " $3; return $1 }
      function d(i) { return $i - old[k, i] }
      function pct(x) { return sprintf("%.1f", x) }
      FNR == NR { k = key(); seen[k] = 1; for (i = 1; i <= NF; i++) old[k, i] = $i; next }
      { k = key() }
      $1 == "T" { dt = d(2); next }
      dt < 1 || !(k in seen) { next }  # (under a second since the last: too short to say anything)
      $1 == "D" {
        r = d(3); w = d(7)
        ra = r > 0 ? d(6) / r : 0; wa = w > 0 ? d(10) / w : 0
        printf "%s %s %.0f %.0f %.2f %.0f %.0f %.2f %.2f %.1f\n", t, $2, r / dt, d(5) / 2 / dt, ra, w / dt, d(9) / 2 / dt, wa, d(13) / dt / 1000, d(12) / dt / 10 >> disk
        devs = devs sprintf("%s%s %s%% util, %.2f ms a read, %.0f reads/s", devs == "" ? "" : "; ", $2, pct(d(12) / dt / 10), ra, r / dt)
        next
      }
      $1 == "V" { v[$2] = d(3); next }
      $1 == "C" { tot = 0; for (i = 2; i <= 9; i++) tot += d(i); cpu_ok = tot > 0
        if (cpu_ok) { us = (d(2) + d(3)) / tot * 100; sy = (d(4) + d(7) + d(8)) / tot * 100; io = d(6) / tot * 100; id = d(5) / tot * 100; st = d(9) / tot * 100 }
        next }
      $1 == "P" {
        c = (d(5) + d(6)) / hz / dt * 100; m = d(4) / dt; b = d(7) / hz / dt * 100; q = d(9) / 1e9 / dt * 100
        printf "%s %s %s %s %.0f %s %s %.0f %.0f %.0f %.0f\n", t, $2, $3, pct(c), m, pct(b), pct(q), $10 / 1024, $11 / 1024, $12 / 1024, $13 / 1024 >> procs
        g = $2 == "main" ? "main" : ($2 == "hash" || $2 ~ /^w/) ? "workers" : $2 ~ /^f[0-9]/ ? "fetchers" : $2 ~ /^s[0-9]/ ? "checkers" : "others"
        gc[g] += c; gm[g] += m; gb[g] += b; gn[g]++; gr[g] += $10 / 1024; gp[g] += $13 / 1024
        if (g == "workers" && c >= wc) { wc = c; wr = $2 }
        next
      }
      END {
        if (dt < 1) exit
        printf "%s %.0f %.0f %.1f %.1f %s %s %s %s %s\n", t, v["pgmajfault"] / dt, v["pgpgin"] / dt, v["pswpin"] / dt, v["pswpout"] / dt,
          pct(us), pct(sy), pct(io), pct(id), pct(st) >> vm
        for (g in gn) if (g != "main") printf "%s %s(%d) - %s %.0f %s - %.0f - - %.0f\n", t, g, gn[g], pct(gc[g]), gm[g], pct(gb[g]), gr[g], gp[g] >> procs
        s = "machine " t " · disk: " (devs == "" ? "?" : devs)
        if ("main" in gn) s = s sprintf(" · executor main %s%% CPU, %.0f major faults/s, %s%% waiting on disk, %.0f MB its own", pct(gc["main"]), gm["main"], pct(gb["main"]), gr["main"])
        if ("workers" in gn) s = s sprintf(" · %d workers %s%% CPU in all (busiest %s %s%%), %.0f major faults/s", gn["workers"], pct(gc["workers"]), wr, pct(wc), gm["workers"])
        if ("fetchers" in gn) s = s sprintf(" · %d fetchers %s%% CPU in all", gn["fetchers"], pct(gc["fetchers"]))
        if ("checkers" in gn) s = s sprintf(" · %d signature checkers %s%% CPU in all", gn["checkers"], pct(gc["checkers"]))
        if ("others" in gn) s = s sprintf(" · %d others (the prover; c0...: roles unknown) %s%% CPU in all", gn["others"], pct(gc["others"]))
        s = s sprintf(" · system %.0f major faults/s, %s%% iowait", v["pgmajfault"] / dt, pct(io))
        print s > last
      }' "$RUN/machine.prev" "$now"
  fi
  mv -f "$now" "$RUN/machine.prev"
}

start_node() {  # start_node EXTRA_ARGS...: the node, in the background, its log in $RUN/node.log
  setsid "$BIN" --plain --identity "$IDENTITY" --port "$PORT" --metrics "$METRICS" "$@" \
    >> "$RUN/node.log" 2>&1 < /dev/null &
  local pid=$!
  # (a node whose pid is not written down could be neither watched nor stopped: it is stopped now instead)
  if ! echo "$pid" > "$RUN/node.pid"; then
    kill -TERM "$pid" 2>/dev/null
    echo "step2: cannot write $RUN/node.pid: the node is stopped"
    return 1
  fi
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
  say "stopped. egress this run: $(egress_said) MB"
}

stop_mine() {  # a watcher's stop: only the node and executor it started with
  stop_pid replay "$OWN_REPLAY"
  stop_pid node "$OWN_NODE"
  say "stopped. egress this run: $(egress_said) MB"
}

on_start_signal() {  # a signal while `run` or `snapshot` starts what it will watch: what it started is stopped
  # (until `watch` takes over with its own on_signal: a node started and left behind would hold the port, and
  # the next `run` would take it for one still running)
  trap '' INT TERM
  say "interrupted while starting: stopping what was started"
  if [ -n "${START_REPLAY:-}" ]; then stop_pid replay "$START_REPLAY"; fi
  if [ -n "${START_NODE:-}" ]; then stop_pid node "$START_NODE"; fi
  exit 1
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

# REPLAY_FLAGS and SNAPSHOT_FLAGS may not give what the script itself gives (`replay` takes the last of a
# flag given twice: --workers there would leave $RUN/workers wrong, and --state would load another store).
# Nor may they hold what only a shell would make sense of: they are split at whitespace, nothing more, so a
# quote or a backslash would reach the executor as part of a flag, and a $ or a backtick unexpanded.
flags_ok() {
  local f name
  for name in REPLAY_FLAGS SNAPSHOT_FLAGS; do
    case "${!name}" in
      *[\'\"\\\$\`]*)
        echo "step2: $name may not hold quotes, backslashes, \$ or backticks: it is split at whitespace, not parsed as a shell would ($name=${!name})"
        return 1 ;;
    esac
  done
  for f in ${replay_flags[@]+"${replay_flags[@]}"}; do
    case "$f" in
      --state|--blocks|--live|--node|--workers|--fetchers|--timing|--keep-blocks|--identity|--votes|--transactions|--shadow)
        echo "step2: REPLAY_FLAGS may not give $f: the script gives it (WORKERS, FETCHERS, TIMING, ARCHIVE), or it is not for a receive-only run"
        return 1 ;;
    esac
  done
  for f in ${snapshot_flags[@]+"${snapshot_flags[@]}"}; do
    case "$f" in
      --file|--from|--url|--incremental-file|--incremental-url|--accounts|--nodes|--find|--base|--private|--expect|--peek|--replace)
        echo "step2: SNAPSHOT_FLAGS may not give $f: the script gives where the snapshot comes from and goes"
        return 1 ;;
    esac
  done
}

snapshot_slot() {
  python3 - "$STATE/state.json" <<'PY'
import json
import sys

try:
    with open(sys.argv[1]) as f:
        slot = json.load(f)['slot']
    if type(slot) is not int or slot < 0:
        raise ValueError('invalid slot')
except (OSError, KeyError, TypeError, ValueError) as error:
    sys.exit(f"step2: cannot read the snapshot slot from {sys.argv[1]}: {error}")
print(slot)
PY
}

cmd_snapshot() {
  # (a store is there only once a load has written state.json, its last file; or a run has saved its state on
  # one. Files without either are what a load that was stopped left: the next load writes over them.)
  if [ -e "$STATE/state.json" ]; then
    echo "step2: $STATE holds a store (state.json): a snapshot is loaded already (move it aside to load a newer one)"
    exit 1
  fi
  if [ -e "$STATE/live/bank.bin" ]; then
    echo "step2: $STATE/live holds a run's saved state: move $STATE aside to load a newer snapshot"
    exit 1
  fi
  local leftover=""
  if [ -n "$(ls -A "$STATE" 2>/dev/null)" ]; then
    leftover="$STATE holds files but no state.json: a load that was stopped left them, and this one writes over them"
  fi
  if alive node; then echo "step2: a node is running; stop it first"; exit 1; fi
  flags_ok || exit 1
  printf '%s\n' "$SNAPSHOT_FLAGS" > "$RUN/snapshot-flags" || { echo "step2: cannot write $RUN/snapshot-flags"; exit 1; }
  [ -z "$leftover" ] || say "snapshot: $leftover"
  say "snapshot: a gossip-only node, to learn who serves snapshots (3 minutes), and to watch for incremental ones"
  START_NODE="" START_REPLAY=""
  trap on_start_signal INT TERM
  start_node --duration 14400 || exit 1
  START_NODE=$(cat "$RUN/node.pid")
  # (in the background, so that a signal is acted on at once; a load under way ends first, as ctrl-c ends it)
  sleep 180 &
  wait "$!"
  "$BIN" snapshot --find --nodes "$METRICS" | tee "$RUN/snapshot-find.txt"
  # (every validator found serving one, the fastest first: one that fails, the next is tried)
  local urls=() watcher
  mapfile -t urls < <(awk '$1 == "leansol" && $2 == "snapshot" && $3 == "--url" {print $4}' "$RUN/snapshot-find.txt")
  if [ "${#urls[@]}" = 0 ]; then
    stop_one node
    echo "step2: no validator serves a snapshot just now (see $RUN/snapshot-find.txt); try again later"
    exit 1
  fi
  : > "$RUN/snapshot-load.txt"
  rc=1
  for url in "${urls[@]}"; do
    base=$(basename "${url%%[?#]*}" | cut -d- -f2)
    say "snapshot: loading $url (mainnet: ~127 GiB downloaded, a ~210 GiB store, ~1.5 h)${SNAPSHOT_FLAGS:+, with $SNAPSHOT_FLAGS}"
    # The node stays up meanwhile, for the count of validators announcing it, and for the watcher.
    watch_incremental "$base" &
    watcher=$!
    "$BIN" snapshot --url "$url" --accounts "$STATE" --workers 16 --nodes "$METRICS" ${snapshot_flags[@]+"${snapshot_flags[@]}"} 2>&1 \
      | tee -a "$RUN/snapshot-load.txt"
    rc=${PIPESTATUS[0]}
    # (its curl too, if a copy is under way)
    pkill -P "$watcher" 2>/dev/null; kill "$watcher" 2>/dev/null; wait "$watcher" 2>/dev/null
    [ "$rc" != 0 ] || break
    # (2: the store's own files could not be put in place, which no other source changes)
    if [ "$rc" = 2 ]; then break; fi
    say "snapshot: the load from $url failed (exit code $rc)"
  done
  if [ "$rc" != 0 ]; then
    stop_one node
    say "snapshot: exit code $rc"
    exit "$rc"
  fi
  incremental "$base"
  rc=$?
  stop_one node
  trap - INT TERM
  if [ "$rc" = 2 ]; then say "snapshot: the incremental update left no store; load the full snapshot again"; fi
  [ "$rc" = 0 ] || return "$rc"
  local slot
  slot=$(snapshot_slot) || return 1
  say "snapshot: done; the store is at slot $slot"
}

# The full snapshot is ~20,000 slots old once loaded (on the first EC2 run it was ~50 minutes old when
# found and took ~50 minutes to load); an incremental snapshot on it brings the store to within minutes
# of the tip. But the validators may make a newer full snapshot meanwhile (Agave 4.3.2 makes one every
# 100,000 slots by default, ~6 h at mainnet's pace; some are set to make them more often): their RPC then
# sends incrementals on that one, and of those on ours each keeps only its last (Agave's
# purge_old_snapshot_archives), under a name gossip no longer announces. So while the full snapshot
# loads, a copy of the newest incremental on it is kept, refreshed every $INCR_COPY_EVERY seconds.

watch_incremental() {  # watch_incremental BASE: keeps $RUN/incremental/ holding the newest incremental on BASE
  # It is not a watcher in the sense of `run`/`watch`: it writes no watch.pid, so `run`, `watch` and
  # `stop` never take it for one. It ends when `snapshot` kills it, or by itself once `snapshot` has
  # gone (ctrl-c or a kill does not reach it: a script's background jobs ignore SIGINT).
  # Of those offered, the newest is copied, by the slot in the name (incremental-snapshot-BASE-SLOT-HASH.tar.zst),
  # whatever order discovery gives them in; if one source of it fails, the next; and only one newer than the copy
  # kept. A copy replaces the one kept only once it is a whole archive the loader reads (incremental_copy).
  local base=$1 iurl have copied=0 name slot f
  mkdir -p "$RUN/incremental"
  have=$(newest_copy "$base" | cut -d' ' -f1)
  while sleep 60 && kill -0 "$$" 2>/dev/null; do
    if [ $(( $(date +%s) - copied )) -lt "$INCR_COPY_EVERY" ]; then continue; fi
    "$BIN" snapshot --find --base "$base" --nodes "$METRICS" > "$RUN/find-base.tmp" 2>&1 || continue
    while read -r slot name iurl; do
      [ "$slot" -gt "${have:-0}" ] || break
      if incremental_copy "$iurl" "$name"; then
        have=$slot; copied=$(date +%s)
        say "snapshot: kept a copy of $name"
        # (only the newest copy on this base stays: the others are behind it, and the one being fetched is in
        # .partial/, never one of these)
        newest_copy "$base" | tail -n +2 | cut -d' ' -f2- | while IFS= read -r f; do rm -f -- "$f"; done
        break
      fi
    done < <(offered_incrementals "$base" "$RUN/find-base.tmp")
  done
}

offered_incrementals() {  # offered_incrementals BASE FILE: "SLOT NAME URL" for each incremental `snapshot --find` offers
  # in FILE, the newest first by the slot in its name (the mirrors of one in the order offered); one whose name says
  # another base, or nothing, last, as "-1 - URL". (The lines may be indented, and a URL may end in a query.)
  awk -v base="$1" '$1 == "leansol" && $2 == "snapshot" && $3 == "--incremental-url" {
    n = $4; sub(/[?#].*$/, "", n); sub(/^.*\//, "", n)
    if (n ~ /^incremental-snapshot-[0-9]+-[0-9]+-[0-9A-Za-z]+\.tar\.zst$/ && split(n, p, "-") == 5 && p[3] == base)
      print p[4], n, $4
    else
      print -1, "-", $4
  }' "$2" | sort -s -k1,1nr
}

newest_copy() {  # newest_copy BASE: "SLOT FILE" for each copy kept of an incremental on BASE, the newest first
  local f
  for f in "$RUN/incremental/incremental-snapshot-$1-"*.tar.zst; do
    [ -e "$f" ] && printf '%s %s\n' "$(basename "$f" | cut -d- -f4)" "$f"
  done | sort -k1,1nr
}

incremental_copy() {  # incremental_copy URL NAME: $RUN/incremental/NAME, from URL, if it is a whole archive
  # (curl: -f, an HTTP error is a failure, not a body to keep; -L, a redirect is followed, to http or https only and
  # at most 5 times, as one that is not followed would leave its empty body. Then what the loader reads without
  # loading, --peek: a Zstandard stream, the version file and the manifest, whose lattice hash must be the one
  # the name says. Until all of that holds the copy kept before stays, and the file fetched is not published.)
  local url=$1 name=$2 part="$RUN/incremental/.partial"
  rm -rf -- "$part"
  mkdir -p "$part" || return 1
  if ! curl -fsSL --proto-redir =http,https --max-redirs 5 --max-time 1800 -o "$part/$name" "$url"; then
    say "snapshot: no copy of $name from $url: the download failed"
  elif [ ! -s "$part/$name" ] || [ "$(head -c 4 "$part/$name" | od -An -tx1 | tr -d ' \n')" != 28b52ffd ]; then
    say "snapshot: no copy of $name from $url: what came is not a Zstandard archive ($(wc -c < "$part/$name" | tr -dc 0-9) bytes)"
  elif ! "$BIN" snapshot --incremental-file "$part/$name" --peek --nodes "$METRICS" ${snapshot_flags[@]+"${snapshot_flags[@]}"} \
      < /dev/null > "$RUN/incremental-peek.txt" 2>&1; then
    say "snapshot: no copy of $name from $url: the loader cannot read it ($(tail -n 1 "$RUN/incremental-peek.txt"))"
  elif mv "$part/$name" "$RUN/incremental/$name"; then
    rm -rf -- "$part"
    return 0
  fi
  rm -rf -- "$part"
  return 1
}

incremental() {  # incremental BASE: applies the newest incremental on BASE that can be had; the store stays good if none
  local base=$1 source iurl f
  source=$(printf '%s' "$url" | sed -E 's|^http://([^/]+).*|\1|')
  # 1. the newest, from the validator the full snapshot came from (if it has made no newer full snapshot)
  say "snapshot: the newest incremental snapshot on slot $base, from $source"
  "$BIN" snapshot --incremental-url "http://$source" --accounts "$STATE" --nodes "$METRICS" ${snapshot_flags[@]+"${snapshot_flags[@]}"} 2>&1 \
    | tee "$RUN/snapshot-incremental.txt"
  case "${PIPESTATUS[0]}" in 0) return 0 ;; 2) return 2 ;; esac
  # 2. from any validator gossip says serves one on it, the newest first
  "$BIN" snapshot --find --base "$base" --nodes "$METRICS" | tee "$RUN/snapshot-find-incremental.txt"
  while IFS= read -r iurl; do
    say "snapshot: trying $iurl"
    "$BIN" snapshot --incremental-url "$iurl" --accounts "$STATE" --nodes "$METRICS" ${snapshot_flags[@]+"${snapshot_flags[@]}"} < /dev/null 2>&1 \
      | tee -a "$RUN/snapshot-incremental.txt"
    case "${PIPESTATUS[0]}" in 0) return 0 ;; 2) return 2 ;; esac
  done < <(offered_incrementals "$base" "$RUN/snapshot-find-incremental.txt" | cut -d' ' -f3-)
  # 3. the copies kept while the full snapshot loaded, the newest first (by the slot in the name:
  # incremental-snapshot-BASE-SLOT-HASH.tar.zst)
  while IFS= read -r f; do
    say "snapshot: applying the copy $f"
    "$BIN" snapshot --incremental-file "$f" --accounts "$STATE" --nodes "$METRICS" ${snapshot_flags[@]+"${snapshot_flags[@]}"} < /dev/null 2>&1 \
      | tee -a "$RUN/snapshot-incremental.txt"
    case "${PIPESTATUS[0]}" in 0) return 0 ;; 2) return 2 ;; esac
  done < <(for f in "$RUN/incremental/incremental-snapshot-$base-"*.tar.zst; do
             [ -e "$f" ] && printf '%s %s\n' "$(basename "$f" | cut -d- -f4)" "$f"
           done | sort -k1,1nr | cut -d' ' -f2-)
  snapshot_slot >/dev/null || return 1
  say "snapshot: no incremental snapshot on slot $base could be applied: the store stays at that full snapshot (it is good, only older)"
}

cmd_run() {
  if watcher_alive; then echo "step2: a watcher is still running (pid $(cat "$RUN/watch.pid")): '$0 stop' first"; exit 1; fi
  snapshot_slot >/dev/null || { echo "step2: no state: run '$0 snapshot' first"; exit 1; }
  if alive node || alive replay; then echo "step2: already running ($0 status, $0 stop)"; exit 1; fi
  flags_ok || exit 1
  rm -f "$RUN/metrics.prom"  # counters belong to the node about to start
  # (the run's files, each written before anything starts: the egress cap counts from tx0 (egress), the watcher
  # needs t0, and MAX_HOURS counts from t0-boot)
  local tx0 logstart=0 boot up
  if ! tx0=$(tx_reading); then
    echo "step2: cannot read the bytes sent on the default route's interface (/proc/net/dev): the egress cap could not be kept"; exit 1
  fi
  boot=$(boot_id); up=$(uptime_s) || up=""
  # (replay.log is appended to by every run: where this run's executor starts saying things, `run_log`)
  [ -f "$RUN/replay.log" ] && logstart=$(wc -c < "$RUN/replay.log" | tr -dc 0-9)
  rm -f "$RUN/t0-boot" "$RUN/egress"
  if ! { echo "${tx0#* }" > "$RUN/tx0" && echo "$tx0 0" > "$RUN/egress" && date +%s > "$RUN/t0" \
      && { [ -z "$boot" ] || [ -z "$up" ] || echo "$boot $up" > "$RUN/t0-boot"; } && echo "$WORKERS" > "$RUN/workers" \
      && printf '%s\n' "$REPLAY_FLAGS" > "$RUN/replay-flags" && echo "${logstart:-0}" > "$RUN/replay-log-start"; }; then
    echo "step2: cannot write the run's files in $RUN"; exit 1
  fi
  say "run: node on UDP $PORT (gossip, shreds, repair), metrics $METRICS; executor with $WORKERS workers${FETCHERS:+, $FETCHERS fetchers}${TIMING:+, TIMING=$TIMING}${REPLAY_FLAGS:+, $REPLAY_FLAGS}"
  START_NODE="" START_REPLAY=""
  trap on_start_signal INT TERM
  start_node --tvu-port "$PORT" --state "$STATE" --spool "$SPOOL" || exit 1
  START_NODE=$(cat "$RUN/node.pid")
  # (in the background, so that a signal is acted on at once)
  sleep 20 &
  wait "$!"
  alive node || { say "the node exited at once: see $RUN/node.log"; exit 1; }
  # No --identity (it would lead blocks), no --votes, no --transactions.
  # (the optional arguments, each one word, as $DATA can hold a space)
  local opts=()
  if [ -n "$FETCHERS" ]; then opts+=(--fetchers "$FETCHERS"); fi
  if [ "$TIMING" = 1 ]; then opts+=(--timing); fi
  # (with ARCHIVE=1, a block a save passes is moved to $BLOCKS_KEPT, not deleted: none is lost between two
  # samples, as 9,786 slots of run 4's were, in 89 runs, each ending at a save)
  if [ "$ARCHIVE" = 1 ]; then mkdir -p "$BLOCKS_KEPT"; opts+=(--keep-blocks "$BLOCKS_KEPT"); fi
  setsid "$BIN" replay --state "$STATE" --blocks "$SPOOL" --live --node "$METRICS" --workers "$WORKERS" ${opts[@]+"${opts[@]}"} \
    ${replay_flags[@]+"${replay_flags[@]}"} \
    >> "$RUN/replay.log" 2>&1 < /dev/null &
  local replay=$!
  # (an executor whose pid is not written down could be neither watched nor stopped: both are stopped now instead)
  if ! echo "$replay" > "$RUN/replay.pid"; then
    say "cannot write $RUN/replay.pid: stopping the executor and the node"
    kill -TERM "$replay" 2>/dev/null
    stop_one node
    exit 1
  fi
  START_REPLAY=$replay
  # (cmd_watch puts its own on_signal in place of on_start_signal, for the node and executor it finds)
  cmd_watch
}

run_log() {  # replay.log from where this run's executor started (replay-log-start, written by `run`): what earlier
  # runs said there, a bank hash differing among it, is not this run's. (All of it if there is no such mark,
  # or the log is shorter than it.)
  local from size
  from=$(cat "$RUN/replay-log-start" 2>/dev/null)
  case "$from" in ''|*[!0-9]*) from=0 ;; esac
  size=$(wc -c < "$RUN/replay.log" 2>/dev/null | tr -dc 0-9)
  [ "${size:-0}" -ge "$from" ] || from=0
  tail -c +"$((from + 1))" "$RUN/replay.log" 2>/dev/null
}

sample() {  # one line of figures; sets $why when a stop condition holds
  local hours egress disk mem last lag ms tip bad verified invalid served b
  hours=$(( $(run_seconds) / 3600 ))
  # (a reading that cannot be had is said as ?; the watcher stops the run once the egress or the disk has gone
  # unread for 3 samples in a row, as its limit can no longer be kept. Only the watcher moves the egress count
  # on: `status` reads it.)
  if [ -n "$OWN_NODE$OWN_REPLAY" ]; then b=$(egress_count); else b=$(egress_bytes); fi
  if [ -n "$b" ]; then egress=$((b / 1000000)); EGRESS_UNREAD=0; else egress="?"; EGRESS_UNREAD=$((EGRESS_UNREAD + 1)); fi
  if disk=$(df --output=pcent "$DATA" 2>/dev/null | tail -n 1 | tr -dc 0-9) && [ -n "$disk" ]; then DISK_UNREAD=0
  else disk="?"; DISK_UNREAD=$((DISK_UNREAD + 1)); fi
  mem=$(free -g | awk '/^Mem:/ {print $3 "/" $2 " GiB"}')
  last=$(run_log | grep -E '^slot [0-9]+: [0-9]+ blocks executed' | tail -n 1)
  lag=$(printf '%s' "$last" | sed -nE 's/.* ([0-9]+) slots behind$/\1/p')
  ms=$(printf '%s' "$last" | sed -nE 's/.* ([0-9]+) ms a block .*/\1/p')
  # Both watch and status can sample. Keep the last complete scrape for offline run-review.
  local scrape="$RUN/metrics.$$.tmp" current=/dev/null
  if curl -fs --max-time 3 "http://$METRICS/metrics" > "$scrape" && [ -s "$scrape" ]; then
    current=$scrape
  fi
  tip=$(metric "$current" leansol_tip_slot); bad=$(metric "$current" leansol_signatures_bad_total)
  verified=$(metric "$current" leansol_blocks_verified_total); invalid=$(metric "$current" leansol_blocks_invalid_total)
  served=$(metric "$current" leansol_repairs_served_total)
  if [ "$current" = "$scrape" ]; then mv -f "$scrape" "$RUN/metrics.prom"
  else rm -f "$scrape"; fi
  say "tip ${tip:-?} · executed to $(printf '%s' "$last" | sed -nE 's/^slot ([0-9]+):.*/\1/p') (${lag:-?} behind, ${ms:-?} ms a block)" \
    "· blocks verified ${verified:-?}, invalid ${invalid:-?}, bad signatures ${bad:-?}, repairs served ${served:-?}" \
    "· egress ${egress} MB · disk ${disk}% · memory $mem · load $(cut -d' ' -f1-3 /proc/loadavg)"
  why=""
  # (not in a pipe: grep -q ends at the first match, and pipefail would take the reader's SIGPIPE for none)
  if grep -q 'the chain made final a block whose bank hash differs' < <(run_log); then
    why="a final block's bank hash differs from ours (replay.log): a client bug to investigate"
  elif ! alive_own replay; then why="the executor exited (tail of replay.log)"
  elif ! alive_own node; then why="the node exited (tail of node.log)"
  elif [ "$egress" != "?" ] && [ "$egress" -gt $((EGRESS_CAP_GB * 1000)) ]; then why="egress passed $EGRESS_CAP_GB GB"
  elif [ "$EGRESS_UNREAD" -ge 3 ]; then
    why="the bytes sent could not be read for $EGRESS_UNREAD samples (no default route, or no count for its interface in /proc/net/dev): the egress cap cannot be kept"
  elif [ "$disk" != "?" ] && [ "$disk" -ge "$DISK_MAX_PCT" ]; then why="disk at ${disk}%"
  elif [ "$DISK_UNREAD" -ge 3 ]; then why="the disk's use could not be read for $DISK_UNREAD samples (df $DATA): DISK_MAX_PCT cannot be kept"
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

keep_blocks() {  # with ARCHIVE=1: a hard link in $BLOCKS_KEPT to each block in the spool now; fails if one is not kept
  # (the executor moves the blocks below each state it saves to $BLOCKS_KEPT, `--keep-blocks`; these are the
  # ones above it, not yet final: a link keeps the file, at no cost in copying, as the spool and $RUN share the
  # data disk; where they do not, a copy, put in place whole. Files already there are left as they are, and so is
  # a block the executor moved meanwhile.)
  [ "$ARCHIVE" = 1 ] || return 0
  mkdir -p "$BLOCKS_KEPT" || return 1
  local f name to rc=0
  for f in "$SPOOL"/*.block; do
    name=${f##*/}
    to=$BLOCKS_KEPT/$name
    [ -e "$to" ] && continue
    ln "$f" "$to" 2>/dev/null && continue
    if [ -e "$f" ] && [ ! -e "$to" ]; then
      if cp -p "$f" "$BLOCKS_KEPT/.$name.part" 2>/dev/null && mv -f "$BLOCKS_KEPT/.$name.part" "$to"; then continue; fi
      rm -f "$BLOCKS_KEPT/.$name.part"
    fi
    [ -e "$to" ] || [ ! -e "$f" ] || rc=1
  done
  return "$rc"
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
  DEVICES=$(data_devices | tr '\n' ' ')
  say "machine samples: disk ${DEVICES:-?}into disk.log, vm.log, procs.log"
  if [ "$ARCHIVE" = 1 ]; then say "keeping every block of the run: hard links in $BLOCKS_KEPT, each sample"; fi
  if [ "$(cat /proc/sys/kernel/task_delayacct 2>/dev/null)" != 1 ]; then
    say "kernel.task_delayacct is off: the time waiting on disk per process reads 0 (deploy/ec2/setup.sh sets it)"
  fi
  machine_raw > "$RUN/machine.prev"  # (from now: not from an earlier watcher's last sample)
  while :; do
    machine_sample  # (the first, at once, is too short a time to count and writes nothing)
    keep_blocks || say "ARCHIVE: blocks in $SPOOL could not be kept in $BLOCKS_KEPT (each is tried again next sample;" \
      "an upload's blocks-check says which executed are missing)"
    sample
    if [ -s "$RUN/machine.last" ]; then say "$(cat "$RUN/machine.last")"; fi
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

# The executor's checkpoint advances beyond state.json's original snapshot.
# Periodic saves omit their hash from replay.log; bank.bin records it atomically.
saved_state() {
  local bank="$STATE/live/bank.bin" saved
  if [ -e "$bank" ]; then
    python3 - "$bank" <<'PY'
import sys
from pathlib import Path

with Path(sys.argv[1]).open('rb') as f:
    data = f.read(16385)
size = {b'LSBANK01': 2152, b'LSBANK02': 2168}.get(data[:8])
if size is None or not size <= len(data) <= 16384 or (len(data) - size) % 32:
    sys.exit('invalid executor checkpoint')
raw = data[24:56]
n = int.from_bytes(raw, 'big')
digits = ''
while n:
    n, digit = divmod(n, 58)
    digits = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'[digit] + digits
bank_hash = '1' * (len(raw) - len(raw.lstrip(bytes(1)))) + digits
print(f"saved at slot {int.from_bytes(data[8:16], 'little')}, bank hash {bank_hash}")
PY
    return
  fi
  # (replay.log is every run's, on this store and those before it: a save counts only if it is of this store, at
  # or above its snapshot's slot, and after the last run that started from that snapshot, if one did)
  local from
  from=$(snapshot_slot 2>/dev/null) || from=""
  saved=$(awk -v from="$from" '$1 == "state" && $2 == "slot" && $4 == "bank" {
    s = $3; sub(/,$/, "", s)
    if (from != "" && s == from) last = ""
    next
  }
  $1 == "state" && $2 == "saved" && $3 == "at" && $4 == "slot" {
    sub(/[,:]$/, "", $5)
    if ($5 ~ /^[0-9]+$/ && (from == "" || $5 + 0 >= from + 0))
      last = "saved at slot " $5 ", bank hash " ($6 == "bank" && $7 == "hash" && NF >= 8 ? $8 : "unknown")
  } END {print last}' "$RUN/replay.log" 2>/dev/null)
  echo "${saved:-no executor save recorded${from:+ on this store (its snapshot: slot $from)}}"
}

cmd_status() {
  if alive node; then n=running; else n=stopped; fi
  if alive replay; then r=running; else r=stopped; fi
  local saved
  saved=$(saved_state) || saved="executor checkpoint unreadable"
  echo "node $n, executor $r · $saved"
  [ -f "$RUN/t0" ] && { sample; [ -z "$why" ] || echo "stop condition: $why"; }
  # (the watcher's last machine sample: status takes none of its own)
  if [ -s "$RUN/machine.last" ]; then cat "$RUN/machine.last"; else echo "machine: no sample yet (the watcher writes one each minute)"; fi
}

cpu_ticks() {  # cpu_ticks PID...: "PID utime+stime" for each
  local p
  for p in "$@"; do
    awk -v p="$p" '{sub(/^.*\) /, ""); split($0, f, " "); print p, f[12] + f[13]}' "/proc/$p/stat" 2>/dev/null
  done
}

record_profile() {  # PID SECONDS FILE: keep the sampled executable's hash beside its profile
  local pid=$1 secs=$2 data=$3 digest
  [ ! -e "$data" ] || { echo "profile: $data already exists"; return 1; }
  digest=$(sha256sum < "/proc/$pid/exe") || { echo "profile: cannot hash pid $pid's executable"; return 1; }
  (set -C; printf '%s\n' "${digest%% *}" > "$data.sha256") || return 1
  if ! nice perf record -q -F 499 -g -p "$pid" -o "$data" -- sleep "$secs"; then
    rm -f "$data.sha256"
    return 1
  fi
}

cmd_profile() {  # profile [SECONDS [PID]]: perf on the executor's main process and its busiest worker, at once
  # (PID, from profile-at: the executor it waited on, which replay.pid must still name)
  local secs=${1:-60} pid i workers=() busiest stamp out p role name jobs=() files=() recorded=() rc=0
  case "$secs" in ''|*[!0-9]*|0) echo "step2: profile [SECONDS], a whole number (60 if left out)"; exit 1 ;; esac
  alive replay || { echo "step2: the executor is not running"; exit 1; }
  command -v perf >/dev/null || { echo "step2: perf is not installed (deploy/ec2/setup.sh installs it)"; exit 1; }
  pid=$(cat "$RUN/replay.pid")
  if [ -n "${2:-}" ] && [ "$pid" != "$2" ]; then echo "step2: the executor waited on (pid $2) is no longer the one running (pid $pid)"; return 1; fi
  # (the workers and the one hashing accounts aside, by the roles the executor wrote down: `child_roles`)
  while read -r p role; do
    case "$role" in w[0-9]*|hash) workers+=("$p") ;; esac
  done < <(child_roles "$pid")
  if [ ${#workers[@]} = 0 ] && [ -n "$(pgrep -P "$pid")" ]; then
    echo "profile: no list of the executor's processes by role ($STATE/replay/children): its main process only"
  fi
  busiest=""
  if [ ${#workers[@]} -gt 0 ]; then
    # (the one that used the most CPU over 2 seconds; the hashing process counts as a worker)
    busiest=$( { cpu_ticks "${workers[@]}"; sleep 2; cpu_ticks "${workers[@]}"; } \
      | awk '{if ($1 in a) {d = $2 - a[$1]; if (d >= best) {best = d; b = $1}} else a[$1] = $2} END {print b}')
  fi
  stamp=$(date -u +%Y%m%dT%H%M%SZ)
  mkdir -p "$RUN/perf"
  out="$RUN/profile-$stamp.txt"
  echo "profile: the executor (pid $pid)${busiest:+ and its busiest worker (pid $busiest)} for ${secs}s, into $out"
  # (perf attaches to the running processes and samples them at 499 Hz; nothing is stopped or restarted)
  for p in "$pid" $busiest; do
    if [ "$p" = "$pid" ]; then name=main; else name=worker-$p; fi
    record_profile "$p" "$secs" "$RUN/perf/$name-$stamp.data" > "$RUN/perf/$name-$stamp.log" 2>&1 &
    jobs+=("$!")
    files+=("$RUN/perf/$name-$stamp.data")
  done
  for i in "${!jobs[@]}"; do
    if wait "${jobs[i]}" && [ -s "${files[i]}" ]; then recorded+=("${files[i]}"); else rc=1; fi
  done
  {
    echo "# perf, ${secs}s from $stamp; the data files are in $RUN/perf (kept: remove them when done)."
    echo "# On-CPU time only: time asleep waiting on disk or on another process is not here (see procs.log)."
    for p in "$pid" $busiest; do
      if [ "$p" = "$pid" ]; then name=main; else name=worker-$p; fi
      echo
      echo "## $name (pid $p)"
      if [ ! -s "$RUN/perf/$name-$stamp.data" ]; then
        echo "no profile: $(tail -n 3 "$RUN/perf/$name-$stamp.log")"
        continue
      fi
      echo "### by binary (the kernel, leansol, JIT code shows as [unknown] or an anonymous map)"
      perf report -i "$RUN/perf/$name-$stamp.data" --stdio --no-children --sort dso -g none 2>/dev/null \
        | grep -v '^#' | grep -v '^ *$' | head -n 12
      echo "### by function"
      perf report -i "$RUN/perf/$name-$stamp.data" --stdio --no-children --sort dso,symbol -g none 2>/dev/null \
        | grep -v '^#' | grep -v '^ *$' | head -n 60
    done
  } > "$out"
  cat "$out"
  if [ "${#recorded[@]}" -gt 0 ]; then
    "$REPO/deploy/ec2/name-profile.sh" "${recorded[@]}" | tee -a "$out" || rc=1
  fi
  return "$rc"
}

executed_slot() {  # the slot of the executor's last "N blocks executed" line in replay.log (0 if none yet)
  local s
  s=$(run_log | grep -E '^slot [0-9]+: [0-9]+ blocks executed' | tail -n 1 | sed -nE 's/^slot ([0-9]+):.*/\1/p')
  echo "${s:-0}"
}

cmd_profile_at() {  # profile-at SLOT [SECONDS]: waits for the executor to pass SLOT, then profiles it for SECONDS (300)
  local slot=${1:-} secs=${2:-300} now pid started gen
  case "$slot" in ''|*[!0-9]*) echo "step2: profile-at SLOT [SECONDS], SLOT a slot number"; exit 1 ;; esac
  case "$secs" in ''|*[!0-9]*|0) echo "step2: profile-at SLOT [SECONDS], SECONDS a whole number"; exit 1 ;; esac
  alive replay || { echo "step2: the executor is not running"; exit 1; }
  # (the executor of now, and its run: a later run's executor, in its place by the time the slot is passed, is not
  # the one asked about, and its log is not this one's)
  pid=$(cat "$RUN/replay.pid"); started=$(proc_start "$pid"); gen=$(cat "$RUN/replay-log-start" 2>/dev/null)
  say "profile-at: a ${secs}s profile once the executor (pid $pid) passes slot $slot (now at $(executed_slot))"
  # (it ends by itself: when the slot is passed, or when the executor is no longer running)
  while :; do
    now=$(executed_slot)
    if ! running "$pid" || [ "$(cat "$RUN/replay.pid" 2>/dev/null)" != "$pid" ] || [ "$(proc_start "$pid")" != "$started" ] \
        || [ "$(cat "$RUN/replay-log-start" 2>/dev/null)" != "$gen" ]; then
      say "profile-at: the executor (pid $pid) stopped or was replaced before slot $slot (it was at $now): no profile"; exit 1
    fi
    if [ "$now" -ge "$slot" ]; then
      say "profile-at: the executor is at slot $now: profiling"
      cmd_profile "$secs" "$pid" || return 1
      say "profile-at: done"
      return 0
    fi
    sleep "${PROFILE_AT_EVERY:-2}"
  done
}

cmd_copy_state() {  # copy-state NAME: a copy of the saved state in $DATA/state-NAME, with nothing running
  local name=${1:-} to
  case "$name" in ''|*[!A-Za-z0-9_-]*) echo "step2: copy-state NAME, NAME of letters, digits, - and _"; exit 1 ;; esac
  # (upload sends each copy to state-NAME/, and the state the executor saved last to state-final/: a copy named
  # final would be sent where that goes, and the two mixed)
  if [ "$name" = final ]; then echo "step2: copy-state final: upload keeps state-final/ for the state as the executor last saved it; choose another NAME"; exit 1; fi
  to="$DATA/state-$name"
  if watcher_alive || alive node || alive replay; then echo "step2: still running: '$0 stop' first (the executor saves its state as it stops)"; exit 1; fi
  [ -n "$(ls -A "$STATE" 2>/dev/null)" ] || { echo "step2: no state in $STATE"; exit 1; }
  [ -e "$to" ] && { echo "step2: $to is there already"; exit 1; }
  local saved
  saved=$(saved_state) || saved="executor checkpoint unreadable"
  say "copy-state: copying $STATE ($(du -sh "$STATE" | cut -f1)) to $to · $saved"
  local t=$SECONDS
  # (a copy that failed before left $to.part: cp -a into an existing directory would copy $STATE inside it, and
  # the old partial copy would be the one named $to. It goes first.)
  if [ -e "$to.part" ]; then
    say "copy-state: removing $to.part, a copy that did not finish"
    rm -rf -- "$to.part" || { say "copy-state: cannot remove $to.part"; exit 1; }
  fi
  if ! cp -a --reflink=auto "$STATE" "$to.part"; then say "copy-state: the copy failed (the partial one is $to.part)"; exit 1; fi
  if ! cmp -s "$STATE/state.json" "$to.part/state.json"; then
    say "copy-state: $to.part/state.json is not $STATE's: the copy is not named $to"; exit 1
  fi
  if ! mv "$to.part" "$to"; then say "copy-state: the copy could not be named $to (it is $to.part)"; exit 1; fi
  say "copy-state: done in $((SECONDS - t)) s: $to"
}

# Count the files the CLI confirms, including successes within a failed recursive
# copy. Collect output outside $RUN so uploading upload.log cannot grow it mid-copy.
upload_path() {
  local source=$1 target=$2 report bytes rc=0
  shift 2
  report=$(mktemp) || return 1
  aws s3 cp --no-progress "$@" "$source" "$target" > "$report" 2>&1 || rc=1
  bytes=$(python3 - "$report" "$target" <<'PY'
import os
import sys

total = 0
with open(sys.argv[1], errors='surrogateescape') as lines:
    for line in lines:
        if line.startswith('upload: '):
            local, sep, _ = line[8:].rpartition(' to ' + sys.argv[2])
            if not sep:
                sys.exit('upload: cannot identify the uploaded file in ' + line.rstrip())
            total += os.path.getsize(local)
print(total)
PY
  ) || rc=1
  cat "$report" >> "$RUN/upload.log" || rc=1
  rm -f "$report"
  sent=$((sent + ${bytes:-0}))
  return "$rc"
}

cmd_upload() {  # upload s3://BUCKET/PREFIX: what the run kept, to S3, with nothing running
  local dest=${1:-} rc=0 sent=0 d t=$SECONDS
  case "$dest" in s3://?*) ;; *) echo "step2: upload s3://BUCKET/PREFIX"; exit 1 ;; esac
  dest=${dest%/}
  # (after the run only: what goes to S3 leaves by the network interface, which the egress cap counts)
  if watcher_alive || alive node || alive replay; then echo "step2: still running: '$0 stop' first (an upload now would count against the egress cap)"; exit 1; fi
  command -v aws >/dev/null || { echo "step2: the AWS CLI is not installed (sudo snap install aws-cli --classic)"; exit 1; }
  # (state-final/ is the current state's, below: a copy named so, by an earlier version of copy-state, would be
  # mixed with it)
  if [ -e "$DATA/state-final" ]; then
    echo "step2: $DATA/state-final would go where the current state goes (state-final/): rename it first (mv $DATA/state-final $DATA/state-NAME)"; exit 1
  fi
  # (the blocks still in the spool kept too; then whether every block the executor executed is kept: the
  # upload goes on either way, and fails at the end if one is missing, or if that could not be checked)
  # (blocks-check: 0, all kept; 1, one missing; 2, a log with no blocks executed, said and no failure;
  # anything else, the check did not finish)
  local blocks_rc=0 kept_rc=0
  if [ "$ARCHIVE" = 1 ] && [ -f "$RUN/replay.log" ]; then
    keep_blocks || { kept_rc=1; say "upload: blocks in $SPOOL could not be kept in $BLOCKS_KEPT"; }
    mkdir -p "$BLOCKS_KEPT"
    python3 -I "$REPO/deploy/ec2/blocks-check.py" --log "$RUN/replay.log" --dir "$BLOCKS_KEPT" > "$RUN/blocks-check.txt" 2>&1 || blocks_rc=$?
    case "$blocks_rc" in
      0|1) say "upload: $(tail -n 1 "$RUN/blocks-check.txt")" ;;
      2) say "upload: $(tail -n 1 "$RUN/blocks-check.txt")"; blocks_rc=0 ;;
      *) say "upload: the blocks check did not finish (exit code $blocks_rc; see $RUN/blocks-check.txt): whether every block executed is kept is not known" ;;
    esac
  fi
  say "upload: $RUN (logs, samples, profiles, blocks) to $dest/step2"
  upload_path "$RUN" "$dest/step2" --recursive --exclude upload.log || rc=1
  for d in "$DATA"/state-*; do
    [ -d "$d" ] || continue
    case "$d" in *.part) continue ;; esac
    say "upload: $d ($(du -sh "$d" | cut -f1)) to $dest/$(basename "$d")"
    upload_path "$d" "$dest/$(basename "$d")" --recursive || rc=1
  done
  # Keep the executor's final checkpoint and replay cache without copying the account store again.
  for d in live replay; do
    [ -d "$STATE/$d" ] || continue
    upload_path "$STATE/$d" "$dest/state-final/$d" --recursive || rc=1
  done
  if [ -f "$STATE/state.json" ]; then
    upload_path "$STATE/state.json" "$dest/state-final/state.json" || rc=1
  fi
  upload_path "$RUN/upload.log" "$dest/step2/upload.log" || rc=1
  if [ "$rc" = 0 ]; then say "upload: done in $((SECONDS - t)) s, $sent bytes sent"
  else say "upload: FAILED in part after $((SECONDS - t)) s, $sent bytes sent (see $RUN/upload.log)"; exit 1; fi
  if [ "$blocks_rc" = 1 ]; then say "upload: blocks executed are MISSING from $BLOCKS_KEPT (see $RUN/blocks-check.txt)"; exit 1; fi
  if [ "$blocks_rc" != 0 ]; then say "upload: FAILED to check that every block executed is kept (blocks-check exit code $blocks_rc)"; exit 1; fi
  if [ "$kept_rc" != 0 ]; then say "upload: FAILED to keep every block in $SPOOL in $BLOCKS_KEPT"; exit 1; fi
}

case "${1:-}" in
  snapshot) cmd_snapshot ;;
  run) cmd_run ;;
  watch) cmd_watch ;;
  stop) cmd_stop ;;
  status) cmd_status ;;
  profile) cmd_profile "${2:-}" ;;
  profile-at) cmd_profile_at "${2:-}" "${3:-}" ;;
  copy-state) cmd_copy_state "${2:-}" ;;
  upload) cmd_upload "${2:-}" ;;
  *) sed -n '2,45p' "$0"; exit 1 ;;
esac
