#!/usr/bin/env python3
"""Kills `leansol replay` at many points, and checks that every restart from what it left on the disk either
refuses, saying why, or goes on to exactly the bank hashes of a run that was never stopped.

    tests/crash_points.py [--quick] [--modes M,...] [--points N] [--times N] [--live N] [--twice N] [--faults]
                          [--seed S] [--work DIR] [--blocks K] [--follow F] [--only CATEGORY]

The blocks are made here (tests/transfers/gen.lean: 20 transfers a block among 64 accounts, every 16th making a new
account, each naming its parent's blockhash; and around each epoch's turn, stake accounts made, sent lamports, and
handed to the stake program: gen's STAKES) on top of tests/snapshots/snapshot-444, K of them (default 1,100: across
the first blocks of epochs 4 and 5, slots 480 and 992) and F more (default 1,000) after them. A reference run executes
all K + F once, and its bank hashes are what every restart must give. Each footer states that bank hash, so that a
restart with --live, which builds only on blocks whose footer agrees, executes them too.

A kill: the run executes the K blocks, saving its state (`--save-every`, to STATE/replay, by the same `checkpoint`
that saves --live's in STATE/live), and is stopped with SIGKILL:

  * at a system call (strace's --inject, at the Nth call of a kind on one path): every write, fsync, rename and
    unlink of a save (the log of changes, stake-keys.bin, processed-SLOT.bin, bank.bin, the directory's fsync, the
    status cache of the save before let go), and of an epoch's turn (stakes-EPOCH.bin, rewards.bin); and reads of the
    store, which come mid-block, and during the turn while the epoch's stake rewards are worked out. The points are
    listed from one traced run of the same command, and each is checked to be met (`not reached` otherwise);
  * or at a random time (`--times`), no strace;
  * or the disk refuses one call instead (`--faults`): an fsync failing with EIO, a write with ENOSPC, a rename
    with EIO, at each such point; a write cut short (the file size limit, RLIMIT_FSIZE, at a byte count inside the
    log of a save, as a full disk cuts a write short); and with tests/fail_syscall.py every fsync, rename or write
    failing from the start. The run must then stop, not saying it succeeded.

The restart, from what is on the disk (STATE/replay moved to STATE/live, as a --live run leaves it):

  * `--live` (`--live N` of the points): it must refuse, or start from the state saved and execute the blocks ahead
    with every bank hash its footer's (none `not built on`), then stop on SIGINT saving the same slot again;
    `--twice N`: and that restart is itself killed, at a call of its own save (`--until 1`);
  * then `--resume`: it must refuse, or go on from the last state whose bank.bin was on the disk before the kill
    (from the trace: an older one is a save lost), from that slot's bank hash, and give the reference's bank hash
    for each of the blocks after it, to the last (at least F of them).

The stake accounts met (stake-keys.bin) are not named by the slot of the save they belong to: a kill between its
rename and bank.bin's leaves a newer list with an older bank.bin, longer by the accounts blocks met after it. For
each turn a save comes after (`supersets`), that kill, and the one just before stake-keys.bin's rename (its list
as bank.bin's own save left it): the first's must hold all of the second's and more, and its restart, with
`--stakes-cache` too (made from that list), must go on from bank.bin's slot to the reference's bank hashes, with
each turn's line (`epoch E: N stake accounts, ...`) as the reference's.

Refusing is right only with a message (`leansol replay: ...`); the report counts which, and lists each one where a
state had been saved. Anything else (a bank hash that differs, a start from the wrong slot, a restart that dies
without saying why) is a failure, printed with its point: the kill command and how to redo it.

  --quick: the CI subset: 560 blocks and 200 after them, mode every4 only, a point of each kind and a few more,
  3 times (about a minute). Needs strace for the kill points (none: only the times), python3, build/leansol and
  build/leanc. The work is in /dev/shm where it can be (--work): a save's fsyncs then cost nothing, and a SIGKILL
  leaves what it leaves on a disk (what is lost in a power cut is not tested: tests/checkpoint_durable.sh checks
  that each file is fsynced before it counts).
"""
import argparse
import contextlib
import fcntl
import glob
import os
import random
import re
import resource
import shutil
import signal
import subprocess
import sys
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
B = os.path.join(ROOT, 'build', 'leansol')
LEANC = os.path.join(ROOT, 'build', 'leanc')
SNAP = glob.glob(os.path.join(ROOT, 'tests', 'snapshots', 'snapshot-444-*.tar.zst'))[0]
TURNS = (480, 992, 2016, 4064)
A58 = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'

MODES = {
    'every4': ['--save-every', '4'],
    'every50': ['--save-every', '50'],
    'every1': ['--save-every', '1'],
    'slices': ['--save-every', '4', '--save-slices', '50'],
    'workers': ['--save-every', '4', '--workers', '2'],
}
# the calls a save or a turn makes in STATE/replay, and the reads of the store
TRACED = 'write,open,fsync,rename,unlink,ftruncate,sync_file_range,pread64'


@contextlib.contextmanager
def turn():
    """Each trial holds the lock file CRASH_POINTS_LOCK, if given, while it runs: on a machine shared with
    timed runs that take the same lock (flock), they wait for one trial, not for all."""
    path = os.environ.get('CRASH_POINTS_LOCK', '')
    if not path:
        yield
        return
    with open(path, 'a') as f:
        fcntl.flock(f, fcntl.LOCK_EX)
        try:
            yield
        finally:
            fcntl.flock(f, fcntl.LOCK_UN)


def b58(s):
    n = 0
    for c in s:
        n = n * 58 + A58.index(c)
    return n.to_bytes(32, 'big')


def sh(cmd, **kw):
    return subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, errors='replace', **kw)


def hashes(out):
    """The bank hash of each block a run executed, by slot, and the state it started from (slot, hash)."""
    got, slot, start = {}, None, None
    for line in out.splitlines():
        m = re.match(r'^state        slot (\d+), bank hash (\S+)', line)
        if m:
            start = (int(m.group(1)), m.group(2))
        m = re.match(r'^slot (\d+): \d+ transactions', line)
        if m:
            slot = int(m.group(1))
        m = re.match(r'^  bank hash\s+(\S+)', line)
        if m and slot is not None:
            got[slot] = m.group(1)
    return got, start


def refusal(out):
    lines = [l for l in out.splitlines() if l.startswith('leansol replay: ')]
    return lines[-1][len('leansol replay: '):] if lines else ''


class Fixture:
    def __init__(self, work, kill_blocks, follow):
        self.work = work
        self.kill = kill_blocks
        self.total = kill_blocks + follow
        self.store = os.path.join(work, 'store')
        self.blocks = os.path.join(work, 'blocks')
        self.last = 444 + self.total

    def make(self):
        w = self.work
        stamp = os.path.join(w, f'fixture-{self.total}-stakes')
        if os.path.exists(stamp):
            self.load_ref()
            return
        shutil.rmtree(w, ignore_errors=True)
        os.makedirs(w)
        gen = os.path.join(w, 'gen')
        r = sh([LEANC, '-I', 'rt', '-I', 'lib', '-o', gen, 'tests/transfers/gen.lean'], cwd=ROOT)
        if r.returncode:
            sys.exit('the blocks cannot be made: ' + r.stdout)
        r = sh([B, 'snapshot', '--file', SNAP, '--accounts', self.store, '--one-process', '--workers', '1',
                '--nodes', '127.0.0.1:9'])
        if r.returncode:
            sys.exit('the snapshot does not load: ' + r.stdout[-2000:])
        # first the blocks with footers of zeros, whose bank hashes a run works out; then the same blocks stating them
        first = os.path.join(w, 'blocks0')
        os.makedirs(first)
        sh([gen, self.store, first, str(self.total), '20', '16', '1', '-', '1'])
        out = self.replay(self.fresh('ref0'), first, self.total).stdout
        got, start = hashes(out)
        if len(got) != self.total or start is None:
            sys.exit(f'the reference run executed {len(got)} of {self.total} blocks:\n' + out[-2000:])
        with open(os.path.join(w, 'footers.bin'), 'wb') as f:
            for s in range(445, self.last + 1):
                f.write(b58(got[s]))
        os.makedirs(self.blocks)
        sh([gen, self.store, self.blocks, str(self.total), '20', '16', '1', os.path.join(w, 'footers.bin'), '1'])
        out = self.replay(self.fresh('ref'), self.blocks, self.total).stdout
        with open(os.path.join(w, 'ref.out'), 'w') as f:
            f.write(out)
        again, _ = hashes(out)
        if again != got or out.count('MATCH') != self.total:
            sys.exit('the blocks stating their bank hashes do not execute to them')
        shutil.rmtree(first)
        for d in ('ref0', 'ref'):
            shutil.rmtree(os.path.join(w, d))
        open(stamp, 'w').close()
        self.load_ref()

    def load_ref(self):
        out = open(os.path.join(self.work, 'ref.out')).read()
        self.ref, start = hashes(out)
        self.ref[start[0]] = start[1]
        self.turnsAt = [s for s in TURNS if s <= 444 + self.kill]

    def fresh(self, name):
        s = os.path.join(self.work, name)
        shutil.rmtree(s, ignore_errors=True)
        shutil.copytree(self.store, s)
        return s

    def replay(self, state, blocks, count, flags=(), prefix=(), **kw):
        return sh(list(prefix) + [B, 'replay', '--state', state, '--blocks', blocks, '--count', str(count),
                                  '--signatures', '0'] + list(flags), **kw)


# ---- the points: one traced run of the command a kill stops

class Event:
    def __init__(self, i, name, paths, ret, text):
        self.i, self.name, self.paths, self.ret, self.text = i, name, paths, ret, text


def trace(fx, mode):
    state = fx.fresh(f'trace-{mode}')
    tf = os.path.join(fx.work, f'trace-{mode}.strace')
    r = fx.replay(state, fx.blocks, fx.kill, MODES[mode], ['strace', '-o', tf, '-y', '-s', '48', '-e', 'trace=' + TRACED])
    if r.returncode:
        sys.exit(f'the traced run of {mode} failed:\n' + r.stdout[-2000:])
    events = []
    for line in open(tf):
        m = re.match(r'^(\w+)\((.*)\)\s+= (.*)$', line.rstrip('\n'))
        if not m:
            continue
        name, args, ret = m.groups()
        paths = re.findall(r'^\d+<([^>]*)>', args) + re.findall(r'"(/[^"]*)"', args)
        text = ''
        if name == 'write' and args.startswith('1<'):
            t = re.search(r', "(.*)"', args)
            text = t.group(1) if t else ''
        events.append(Event(len(events), name, [p.replace(state, '{S}') for p in paths], ret, text))
    shutil.rmtree(state)
    return events


def points(fx, events):
    """Each point: the call (its kind, the path strace counts it on, which one of those it is: strace's -P counts a
    call on any of its paths), what it is, the block it falls in or after, and the slot of the last bank.bin put on
    the disk before it (None: none yet)."""
    out, count, saved, last, block, turning = [], {}, None, None, 444, False
    for e in events:
        if e.text:
            m = re.match(r'slot (\d+): ', e.text)
            if m:
                block = int(m.group(1))
                turning = block + 1 in fx.turnsAt
            if e.text.startswith('epoch '):
                turning = False
        for q in set(e.paths):
            count[(e.name, q)] = count.get((e.name, q), 0) + 1
        if not e.paths:
            continue
        key = e.paths[0]
        base = os.path.basename(key)
        what = None
        if key == '{S}/replay':
            what = "save: the directory's fsync" if e.name == 'fsync' else None
        elif key == '{S}/replay/accounts-00.bin':
            what = {'write': 'save: the log written', 'fsync': "save: the log's fsync",
                    'sync_file_range': 'save: the log written (slices)', 'pread64': 'mid-block: the log read'}.get(e.name)
        elif key.startswith('{S}/replay/'):
            f = re.sub(r'\d+', 'N', base.replace('.tmp', ''))
            kind = 'turn' if f.startswith('stakes-') or f == 'rewards.bin' else 'save'
            what = f'{kind}: {f} {e.name}'
            if e.name == 'unlink':
                what = 'save: the status cache of the save before unlinked'
        elif key == '{S}/accounts-00.bin' and e.name == 'pread64':
            what = 'turn: the store read' if turning else 'mid-block: the store read'
        if what:
            out.append({'name': e.name, 'path': key, 'n': count[(e.name, key)], 'what': what, 'saved': saved,
                        'block': block, 'i': e.i})
        if e.name == 'rename' and len(e.paths) == 2:
            m = re.search(r'processed-(\d+)\.bin$', e.paths[1])
            if m:
                last = int(m.group(1))
            if e.paths[1] == '{S}/replay/bank.bin':
                saved = last
    return out


def choose(pts, count, rng, fx):
    """`count` points, each kind of point at least once (where there are enough), more of them near the turns."""
    if count >= len(pts):
        return list(pts)
    byWhat = {}
    for p in pts:
        byWhat.setdefault(p['what'], []).append(p)
    chosen = [rng.choice(v) for v in byWhat.values()]
    near = [p for p in pts if any(t - 6 <= p['block'] <= t + 6 for t in fx.turnsAt) and p not in chosen]
    rng.shuffle(near)
    chosen += near[:max(0, (count - len(chosen)) // 3)]
    rest = [p for p in pts if p not in chosen]
    chosen += rng.sample(rest, max(0, min(len(rest), count - len(chosen))))
    return sorted(chosen[:max(count, len(byWhat))], key=lambda p: p['i'])


# ---- a trial

class Trial:
    def __init__(self, fx, label):
        self.fx, self.label = fx, label
        self.state = fx.fresh('t')
        self.notes = []


def bankSlot(path):
    try:
        b = open(path, 'rb').read(16)
    except FileNotFoundError:
        return None
    if len(b) < 16 or b[:6] != b'LSBANK':
        return 'damaged'
    return int.from_bytes(b[8:16], 'little')


def killAt(fx, state, mode, p, action='signal=KILL', limit=None):
    path = p['path'].replace('{S}', state) if p else ''
    prefix = ['strace', '-o', '/dev/null', '-qq', '-P', path, '-e', 'trace=' + p['name'],
              '-e', f"inject={p['name']}:{action}:when={p['n']}"] if p else []
    kw = {}
    if limit is not None:
        def lim():
            signal.signal(signal.SIGXFSZ, signal.SIG_IGN)
            resource.setrlimit(resource.RLIMIT_FSIZE, (limit, limit))
        kw['preexec_fn'] = lim
    return fx.replay(state, fx.blocks, fx.kill, MODES[mode], prefix, **kw)


def killAfter(fx, state, mode, seconds):
    # (its output to a file: a pipe not read while it runs would stop it, full, at the same block every time)
    with open(state + '.out', 'w+') as f:
        proc = subprocess.Popen([B, 'replay', '--state', state, '--blocks', fx.blocks, '--count', str(fx.kill),
                                 '--signatures', '0'] + MODES[mode], stdout=f, stderr=subprocess.STDOUT)
        time.sleep(seconds)
        proc.kill()
        proc.wait()
        f.seek(0)
        out = f.read()
    os.unlink(state + '.out')
    return proc.returncode, out


def liveRestart(fx, state, wait, kill=None):
    """`replay --live` going on from STATE/live, stopped with SIGINT after `wait` s (or with --until 1 at once, and
    killed at the call `kill`). Returns what is wrong ("" if nothing), whether it refused, and what it said."""
    blocks = os.path.join(fx.work, 'tl-blocks')
    shutil.rmtree(blocks, ignore_errors=True)
    os.makedirs(blocks)
    for f in os.listdir(fx.blocks):
        os.link(os.path.join(fx.blocks, f), os.path.join(blocks, f))
    cmd = [B, 'replay', '--state', state, '--blocks', blocks, '--live', '--fetchers', '0', '--node', '127.0.0.1:9',
           '--signatures', '0']
    if kill is not None:
        path = kill['path'].replace('{L}', state + '/live')
        cmd = ['strace', '-o', '/dev/null', '-qq', '-P', path, '-e', 'trace=' + kill['name'],
               '-e', f"inject={kill['name']}:signal=KILL:when={kill['n']}"] + cmd + ['--until', '1']
        r = sh(cmd, timeout=120)
        return r.returncode, r.stdout
    with open(state + '.out', 'w+') as f:
        proc = subprocess.Popen(cmd, stdout=f, stderr=subprocess.STDOUT)
        try:
            proc.wait(wait)
        except subprocess.TimeoutExpired:
            proc.send_signal(signal.SIGINT)
        proc.wait(120)
        f.seek(0)
        out = f.read()
    os.unlink(state + '.out')
    return proc.returncode, out


def judgeLive(fx, code, out, expect):
    """(outcome, detail) of a --live restart that was not killed."""
    if code != 0:
        why = refusal(out)
        return ('refused', why) if why else ('FAILED', f'exit {code} without saying why: {out[-300:]!r}')
    _, start = hashes(out)
    if start is None:
        return 'FAILED', 'started from no state it names'
    slot, h = start
    if fx.ref.get(slot) != h:
        return 'FAILED', f'started from slot {slot} with bank hash {h}, the reference has {fx.ref.get(slot)}'
    if expect is not None and slot != expect:
        return 'FAILED', f'started from slot {slot}, the last save on the disk was of slot {expect}'
    bad = [l for l in out.splitlines() if 'not built on' in l or 'differs' in l]
    if bad:
        return 'FAILED', bad[0]
    executed = sum(int(x) for x in re.findall(r'(\d+) executed:', out))
    if executed < min(8, fx.last - slot):
        return 'FAILED', f'executed {executed} blocks ahead'
    if f'state        saved at slot {slot}, bank hash {h}' not in out:
        return 'FAILED', 'did not save the state it started from on SIGINT'
    return 'accepted', f'slot {slot}, {executed} blocks ahead with the bank hashes their footers state'


def resume(fx, state, expectAny=None, flags=()):
    """`replay --resume` from STATE/live to the last block; (outcome, detail, slot)."""
    s = bankSlot(os.path.join(state, 'live', 'bank.bin'))
    count = fx.last - s if isinstance(s, int) and s < fx.last else 1
    shutil.rmtree(os.path.join(state, 'replay'), ignore_errors=True)
    r = fx.replay(state, fx.blocks, count, ['--resume'] + list(flags))
    fx.lastOut = r.stdout
    got, start = hashes(r.stdout)
    if r.returncode != 0:
        why = refusal(r.stdout)
        if got:
            return 'FAILED', f'executed {len(got)} blocks, then exit {r.returncode}: {why or r.stdout[-300:]!r}', None
        return ('refused', why, None) if why else ('FAILED', f'exit {r.returncode} without saying why: {r.stdout[-300:]!r}', None)
    if start is None:
        return 'FAILED', 'went on from no state it names', None
    slot, h = start
    if fx.ref.get(slot) != h:
        return 'FAILED', f'went on from slot {slot} with bank hash {h}; the reference has {fx.ref.get(slot)}', slot
    wrong = [s for s in sorted(got) if fx.ref.get(s) != got[s]]
    if wrong:
        s = wrong[0]
        return 'FAILED', f'from slot {slot}: the bank hash of slot {s} is {got[s]}, the reference {fx.ref[s]} ({len(wrong)} differ)', slot
    if sorted(got) != list(range(slot + 1, fx.last + 1)):
        return 'FAILED', f'from slot {slot}: executed {len(got)} blocks, not the {fx.last - slot} to slot {fx.last}', slot
    if expectAny is not None and slot not in expectAny:
        return 'LOST', f'went on from slot {slot}, but the state of slot {max(x for x in expectAny if x is not None)} was saved', slot
    return 'accepted', f'slot {slot}, then {len(got)} bank hashes as the reference\'s', slot


def keysOf(path):
    b = open(path, 'rb').read()
    return [b[k:k + 32] for k in range(0, len(b) - len(b) % 32, 32)]


def turnLines(out):
    return [l for l in out.splitlines() if re.match(r'^epoch \d+: \d+ stake accounts, ', l)]


def supersets(fx, rep, mode, pts):
    """For each turn with a save after it: killed at that save's bank.bin rename, after its stake-keys.bin's (the
    list newer than bank.bin), and at its stake-keys.bin rename (the list bank.bin's own save left); the first list
    must hold the second and more, and the first state's restart, with and without --stakes-cache, go on from
    bank.bin's slot to the reference's bank hashes and turns."""
    refTurns = turnLines(open(os.path.join(fx.work, 'ref.out')).read())
    checked = 0
    for t in fx.turnsAt:
        # (the first save after the turn; with none before it, a kill there leaves no bank.bin to pair a list with)
        after = [p for p in pts if p['what'] == 'save: bank.bin rename' and p['block'] >= t]
        if not after or after[0]['saved'] is None or after[0]['saved'] >= t:
            why = 'no save comes after it' if not after else f"the first save after it (slot {after[0]['block']}) has none before it"
            rep.add('stakes', f'{mode} turn {t}', 'stopped', why + ': no older bank.bin to pair a newer list with')
            continue
        bank = after[0]
        checked += 1
        keys = [p for p in pts if p['what'] == 'save: stake-keys.bin rename' and p['i'] < bank['i']][-1]
        label = f"{mode} turn {t}: saved {bank['saved']}, the save of slot {bank['block']}"
        lists = {}
        for name, p in (('own', keys), ('newer', bank)):
            state = fx.fresh('t-' + name)
            r = killAt(fx, state, mode, p)
            onDisk = bankSlot(os.path.join(state, 'replay', 'bank.bin'))
            if r.returncode not in (-9, 137) or onDisk != bank['saved']:
                rep.add('stakes', label, 'FAILED', f'killed at {p["what"]} #{p["n"]}: exit {r.returncode}, bank.bin of slot {onDisk}')
                break
            lists[name] = (state, keysOf(os.path.join(state, 'replay', 'stake-keys.bin')))
        if len(lists) != 2:
            continue
        own, newer = set(lists['own'][1]), set(lists['newer'][1])
        more = newer - own
        if not own <= newer or not more:
            rep.add('stakes', label, 'FAILED', f'stake-keys.bin: {len(own)} accounts with bank.bin\'s save, {len(newer)} '
                    f'after the next one\'s ({len(more)} more): not a longer list holding the first')
            continue
        state = lists['newer'][0]
        os.rename(os.path.join(state, 'replay'), os.path.join(state, 'live'))
        cached = state + '-cached'
        shutil.rmtree(cached, ignore_errors=True)
        shutil.copytree(state, cached)
        for flags, st in (((), state), (('--stakes-cache',), cached)):
            o, d, _ = resume(fx, st, {bank['saved']}, flags)
            got = turnLines(fx.lastOut)
            # (the turns after bank.bin's slot, each once, as the reference's)
            want = refTurns[len(refTurns) - len([x for x in TURNS if bank['saved'] < x <= fx.last]):]
            if o == 'accepted' and got != want:
                o, d = 'FAILED', f'the turns: {got} where the reference has {refTurns}'
            if o == 'refused':
                o = 'REFUSED A SAVED STATE'
            extra = ' --stakes-cache' if flags else ''
            rep.add('stakes', f'{label}, {len(newer)} stake accounts listed for {len(own)}{extra}', o,
                    d + f', {len(got)} turns as the reference\'s')
        for name in ('own', 'newer'):
            shutil.rmtree(lists[name][0], ignore_errors=True)
        shutil.rmtree(cached, ignore_errors=True)
    if checked == 0:
        rep.add('stakes', f'{mode}', 'FAILED', f'no turn ({fx.turnsAt}) has a save before it and one after it: nothing checked')


# ---- the report

class Report:
    def __init__(self):
        self.rows = []

    def add(self, kind, label, outcome, detail, redo=''):
        self.rows.append((kind, label, outcome, detail, redo))
        mark = 'ok   ' if outcome in ('accepted', 'refused', 'stopped') else 'FAIL '
        print(f'{mark} {kind:7} {label}: {outcome}: {detail}', flush=True)
        if mark == 'FAIL ' and redo:
            print(f'        redo: {redo}', flush=True)

    def summary(self):
        counts = {}
        for kind, _, outcome, _, _ in self.rows:
            counts.setdefault(kind, {}).setdefault(outcome, 0)
            counts[kind][outcome] += 1
        bad = sum(1 for r in self.rows if r[2] not in ('accepted', 'refused', 'stopped'))
        for kind, c in counts.items():
            print(f'{kind:8} ' + ', '.join(f'{v} {k}' for k, v in sorted(c.items())))
        print(f'crash_points: {len(self.rows)} checks, {bad} failed')
        return bad


def runPoint(fx, rep, mode, p, live, twice, action='signal=KILL', kind='kill'):
    label = f"{mode} {p['what']} #{p['n']} (slot {p['block'] + 1}; saved {p['saved']})"
    state = fx.fresh('t')
    r = killAt(fx, state, mode, p, action)
    redo = (f"tests/crash_points.py --modes {mode} --only '{p['what']}' --at {p['n']}"
            + (' --faults' if kind == 'fault' else ''))
    if action == 'signal=KILL':
        if r.returncode not in (-9, 137):
            rep.add(kind, label, 'NOT REACHED', f'exit {r.returncode}', redo)
            return
    else:
        # the disk refused the call: the run must stop, and not with success
        if r.returncode == 0:
            rep.add(kind, label, 'FAILED', 'the disk refused it, and the run ended with success', redo)
            return
        if not refusal(r.stdout):
            rep.add(kind, label, 'FAILED', f'stopped (exit {r.returncode}) without saying why', redo)
            return
    onDisk = bankSlot(os.path.join(state, 'replay', 'bank.bin'))
    if onDisk != p['saved']:
        # (with workers, or saving in slices, how far a run is when a call comes depends on time: the Nth call of a
        # kind can fall in another block than in the traced run. Then the restart is judged by what is on the disk)
        if mode not in ('slices', 'workers'):
            rep.add(kind, label, 'FAILED', f"bank.bin on the disk is of slot {onDisk}, the trace says {p['saved']}", redo)
            return
        label += f', moved: bank.bin of slot {onDisk}'
        p = dict(p, saved=onDisk)
    os.rename(os.path.join(state, 'replay'), os.path.join(state, 'live'))
    if live or twice:
        if twice:
            # a kill of the restart's own save (--until 1: it saves at once), then a restart again
            for k in twice:
                st2 = state + '-2'
                shutil.rmtree(st2, ignore_errors=True)
                shutil.copytree(state, st2)
                code, out = liveRestart(fx, st2, 0, k)
                what = f"then --live killed at {k['name']} {os.path.basename(k['path'])} #{k['n']}"
                if code not in (-9, 137):
                    why = refusal(out)
                    if code != 0 and why:
                        o, d, _ = 'refused', why, None
                    elif code == 0:
                        o, d, _ = resume(fx, st2)
                        what += ' (not reached)'
                    else:
                        o, d = 'FAILED', f'exit {code}'
                else:
                    o, d, _ = resume(fx, st2, {p['saved'] if p['saved'] is not None else 444})
                rep.add('twice', f'{label}, {what}', o, d, redo + ' --twice 1')
                shutil.rmtree(st2)
        code, out = liveRestart(fx, state, 2.5)
        o, d = judgeLive(fx, code, out, p['saved'])
        if o == 'refused' and p['saved'] is not None:
            o = 'REFUSED A SAVED STATE'
        rep.add('live', label, o, d, redo + ' --live 1')
        if o != 'accepted':
            return
    o, d, _ = resume(fx, state, {p['saved'] if p['saved'] is not None or not live else 444})
    if o == 'refused' and p['saved'] is not None:
        o = 'REFUSED A SAVED STATE'
    rep.add(kind, label, o, d, redo)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--quick', action='store_true')
    ap.add_argument('--modes', default='every4,every50,slices,workers')
    ap.add_argument('--points', type=int, default=150, help='kill points of each mode')
    ap.add_argument('--times', type=int, default=20, help='kills at a random time, of each mode')
    ap.add_argument('--live', type=int, default=30, help='of the points, how many restart with --live first')
    ap.add_argument('--twice', type=int, default=10, help='of the points, how many have their --live restart killed too')
    ap.add_argument('--faults', action='store_true')
    ap.add_argument('--fault-points', type=int, default=40)
    ap.add_argument('--seed', type=int, default=1)
    # (in memory where there is a tmpfs: a save's fsyncs then cost nothing, and a kill leaves the same files)
    shm = '/dev/shm' if os.access('/dev/shm', os.W_OK) else os.path.join(ROOT, 'build')
    ap.add_argument('--work', default=os.path.join(shm, f'crash-points-{os.getuid()}'))
    ap.add_argument('--blocks', type=int, default=1100)
    ap.add_argument('--follow', type=int, default=1000)
    ap.add_argument('--only', default='', help='only the points whose description is this')
    ap.add_argument('--at', type=int, default=0, help='with --only: only the Nth call')
    a = ap.parse_args()
    if a.quick:
        a.blocks, a.follow, a.modes, a.points, a.times, a.live, a.twice = 560, 200, 'every4', 16, 3, 2, 1
    rng = random.Random(a.seed)
    os.environ['LC_ALL'] = 'C'
    a.work = os.path.abspath(a.work)
    fx = Fixture(os.path.join(a.work, f'k{a.blocks}-f{a.follow}'), a.blocks, a.follow)
    with turn():
        fx.make()
    print(f'fixture: {fx.total} blocks, slots 445 to {fx.last}; kills within the first {fx.kill} (turns at {fx.turnsAt})')
    rep = Report()
    haveStrace = shutil.which('strace') is not None
    if not haveStrace:
        print('no strace: only kills at random times')
    traced = {}
    for mode in a.modes.split(','):
        if haveStrace:
            with turn():
                events = trace(fx, mode)
            pts = points(fx, events)
            traced[mode] = pts
            if a.only:
                pts = [p for p in pts if p['what'] == a.only and (a.at == 0 or p['n'] == a.at)]
            print(f'{mode}: {len(pts)} kill points in a traced run of {fx.kill} blocks')
            kinds = {}
            for p in pts:
                kinds[p['what']] = kinds.get(p['what'], 0) + 1
            for k in sorted(kinds):
                print(f'    {kinds[k]:6}  {k}')
            if not a.only:
                with turn():
                    supersets(fx, rep, mode, pts)
            chosen = choose(pts, a.points, rng, fx) if not a.only else pts
            liveSet = set(id(p) for p in rng.sample(chosen, min(a.live, len(chosen))))
            twiceSet = set(id(p) for p in rng.sample(chosen, min(a.twice, len(chosen))))
            for p in chosen:
                twice = None
                if id(p) in twiceSet:
                    # the calls of the restart's own save in STATE/live
                    twice = [rng.choice([
                        {'name': 'ftruncate', 'path': '{L}/accounts-00.bin', 'n': 1},
                        {'name': 'fsync', 'path': '{L}/accounts-00.bin', 'n': 1},
                        {'name': 'rename', 'path': '{L}/stake-keys.bin.tmp', 'n': 1},
                        {'name': 'write', 'path': f"{{L}}/processed-{p['saved'] or 444}.bin.tmp", 'n': 1},
                        {'name': 'rename', 'path': '{L}/bank.bin.tmp', 'n': 1},
                        {'name': 'fsync', 'path': '{L}', 'n': 3},
                    ])]
                with turn():
                    runPoint(fx, rep, mode, p, id(p) in liveSet, twice)
            if a.faults:
                faultable = [p for p in pts if p['what'].startswith(('save', 'turn')) and p['name'] in ('fsync', 'write', 'rename')]
                for p in choose(faultable, a.fault_points, rng, fx):
                    action = {'fsync': 'error=EIO', 'write': 'error=ENOSPC', 'rename': 'error=EIO'}[p['name']]
                    with turn():
                        runPoint(fx, rep, mode, p, False, None, action, 'fault')
        if a.times and not a.only:
            # (a time within how long the run takes here, unstopped)
            with turn():
                began = time.monotonic()
                fx.replay(fx.fresh('t'), fx.blocks, fx.kill, MODES[mode])
                took = time.monotonic() - began
        for _ in range(a.times if not a.only else 0):
            seconds = rng.uniform(0.02, 0.95 * took)
            with turn():
                timeKill(fx, rep, mode, seconds)
    if a.faults and not a.only and 'every4' in traced:
        with turn():
            faults(fx, rep, rng, traced.get('every4', []))
    shutil.rmtree(os.path.join(fx.work, 't'), ignore_errors=True)
    sys.exit(1 if rep.summary() else 0)


def timeKill(fx, rep, mode, seconds):
    state = fx.fresh('t')
    code, out = killAfter(fx, state, mode, seconds)
    said = [int(x) for x in re.findall(r'^state        saved at slot (\d+)', out, re.M)]
    label = f'{mode} at {seconds:.3f} s'
    if code == 0:
        rep.add('time', label, 'stopped', 'the run was done before the kill')
        return
    if code not in (-9, 137):
        rep.add('time', label, 'FAILED', f'exit {code}: {refusal(out) or out[-300:]!r}')
        return
    onDisk = bankSlot(os.path.join(state, 'replay', 'bank.bin'))
    # bank.bin is of the last save said to be done, or of the one after (done, but not yet said)
    os.rename(os.path.join(state, 'replay'), os.path.join(state, 'live'))
    o, d, slot = resume(fx, state)
    if o == 'accepted' and said and slot < said[-1]:
        o, d = 'LOST', f'went on from slot {slot}, but the run had said it saved slot {said[-1]}'
    if o == 'refused' and onDisk is not None:
        o = 'REFUSED A SAVED STATE'
    rep.add('time', label + f' (blocks done: {len(hashes(out)[0])}, said saved: {said[-1] if said else None})', o, d)


def faults(fx, rep, rng, pts):
    """The disk refusing every call of a kind from the start (tests/fail_syscall.py), and writes cut short; and a
    restart with --live that cannot cut the log of a killed save back (every ftruncate failing)."""
    fail = os.path.join(ROOT, 'tests', 'fail_syscall.py')
    mode = 'every4'
    tails = [p for p in pts if p['what'] in ("save: the log's fsync", 'save: bank.bin rename') and p['saved'] is not None]
    for p in rng.sample(tails, min(4, len(tails))):
        state = fx.fresh('t')
        label = f"{mode} killed at {p['what']} #{p['n']} (saved {p['saved']}), then --live with every ftruncate failing"
        r = killAt(fx, state, mode, p)
        os.rename(os.path.join(state, 'replay'), os.path.join(state, 'live'))
        log = os.path.join(state, 'live', 'accounts-00.bin')
        counted = int.from_bytes(open(os.path.join(state, 'live', 'bank.bin'), 'rb').read()[16:24], 'little')
        tail = os.path.getsize(log) - counted
        os.makedirs(os.path.join(state, 'b'))
        lr = sh(['python3', '-I', fail, '77', '5', B, 'replay', '--state', state, '--blocks', os.path.join(state, 'b'),
                 '--live', '--until', '1', '--fetchers', '0', '--node', '127.0.0.1:9', '--signatures', '0'], timeout=120)
        why = refusal(lr.stdout)
        if tail > 0 and (lr.returncode == 0 or 'cannot open the log of changes' not in why):
            rep.add('fault', label + f' ({tail} bytes after what bank.bin counts)', 'FAILED',
                    f'went on over bytes it could not cut (exit {lr.returncode})')
            continue
        o, d, _ = resume(fx, state, {p['saved']})
        rep.add('fault', label + f' ({tail} bytes after what bank.bin counts: {why or "went on"})', o, d)
    for nr, err, what in ((74, 5, 'every fsync EIO'), (82, 5, 'every rename EIO'), (1, 28, 'every write ENOSPC')):
        state = fx.fresh('t')
        r = fx.replay(state, fx.blocks, fx.kill, MODES[mode], ['python3', '-I', fail, str(nr), str(err)])
        onDisk = bankSlot(os.path.join(state, 'replay', 'bank.bin'))
        if r.returncode == 0:
            rep.add('fault', what, 'FAILED', 'the run ended with success')
            continue
        if onDisk is not None:
            rep.add('fault', what, 'FAILED', f'bank.bin of slot {onDisk} published')
            continue
        os.rename(os.path.join(state, 'replay'), os.path.join(state, 'live'))
        o, d, _ = resume(fx, state)
        rep.add('fault', what + f' (the run: exit {r.returncode}, {refusal(r.stdout) or "no message: stdout fails too"})', o, d)
    # a write cut short where the file size limit falls inside the log of a save (then EFBIG)
    for limit in (1, 4096, 20000, 41000, 60000, 100001, 250000, 500000, 750000):
        state = fx.fresh('t')
        r = killAt(fx, state, mode, None, limit=limit)
        if r.returncode == 0:
            rep.add('fault', f'file size limit {limit}', 'stopped', 'never reached (every file stays under it)')
            continue
        why = refusal(r.stdout)
        onDisk = bankSlot(os.path.join(state, 'replay', 'bank.bin'))
        if not why:
            rep.add('fault', f'file size limit {limit}', 'FAILED', f'exit {r.returncode} without saying why')
            continue
        os.rename(os.path.join(state, 'replay'), os.path.join(state, 'live'))
        size = os.path.getsize(os.path.join(state, 'live', 'accounts-00.bin'))
        o, d, _ = resume(fx, state, {onDisk})
        if o == 'refused' and onDisk is not None:
            o = 'REFUSED A SAVED STATE'
        rep.add('fault', f'file size limit {limit} (the run: {why}; bank.bin of slot {onDisk}, the log {size} bytes)', o, d)


if __name__ == '__main__':
    main()
