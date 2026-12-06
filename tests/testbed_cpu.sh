#!/bin/sh
# Linux lifecycle accounting includes a worker its parent reaps immediately,
# a grandchild, and a process with a second thread. No proc sampler timing race.
set -eu
cd "$(dirname "$0")/.."
box=$(mktemp -d)
trap 'rm -rf "$box"' EXIT
cat > "$box/replay.py" <<'PY'
import os
import sys
import threading
from pathlib import Path

holder = Path(sys.argv[1])

def note(label):
    with (holder / 'pids').open('a') as f:
        print(label, os.getpid(), os.getppid(), file=f)

def compute():
    done = os.times().user + 0.06
    while os.times().user < done:
        sum(range(150))

note('main')
worker = os.fork()
if not worker:
    note('worker')
    leaf = os.fork()
    if not leaf:
        note('leaf')
        os._exit(0)
    os.waitpid(leaf, 0)
    thread = threading.Thread(target=compute)
    thread.start()
    thread.join()
    os._exit(0)
os.waitpid(worker, 0)
(holder / 'main-user').write_text(str(os.times().user))
sys.exit(17)
PY
rc=0
python3 deploy/ec2/replay-cpu.py "$box/stats" -- python3 "$box/replay.py" "$box" || rc=$?
[ "$rc" -eq 17 ]
python3 - "$box" <<'PY'
import csv
import os
import sys
from pathlib import Path

box = Path(sys.argv[1])
with (box / 'stats').open() as f:
    rows = {r['pid']: r for r in csv.DictReader(f, delimiter='\t')}
found = {}
for line in (box / 'pids').read_text().splitlines():
    label, pid, ppid = line.split()
    row = rows[pid]
    assert row['ppid'] == ppid and row['comm'].startswith('python')
    assert float(row['sys_s']) >= 0 and int(row['max_rss_kib']) > 0
    found[label] = float(row['user_s'])
assert set(found) == {'main', 'worker', 'leaf'} and len(rows) == 3
assert found['worker'] >= 0.04, found  # includes the worker's completed thread
# The main process waited for the worker. Its row still contains only its own CPU.
assert found['main'] <= float((box / 'main-user').read_text()) + 2 / os.sysconf('SC_CLK_TCK'), found
PY
# The node may continue after printing a mismatch. Interrupt its process group
# and require its reaped descendants' counters in the final row of the sweep.
timeout 20 python3 - "$box" <<'PY'
import csv
import os
from pathlib import Path
import signal
import subprocess
import sys

box = Path(sys.argv[1])
command = [sys.executable, 'deploy/ec2/replay-cpu.py', str(box / 'stopped'), '--',
           sys.executable, '-c', 'import os, signal; pid=os.fork(); print(os.getpid(),flush=True); signal.pause()']
with subprocess.Popen(command, stdout=subprocess.PIPE, text=True) as proc:
    try:
        pids = {proc.stdout.readline().strip(), proc.stdout.readline().strip()}
        os.kill(proc.pid, signal.SIGUSR1)
        assert proc.wait(timeout=10) == 128 + signal.SIGKILL
    finally:
        if proc.poll() is None:
            proc.kill()
with (box / 'stopped').open() as f:
    assert {r['pid'] for r in csv.DictReader(f, delimiter='\t')} == pids
PY
