#!/usr/bin/env python3
"""Whether a run kept every block it executed: replay.log's executed blocks against the block files kept.

    deploy/ec2/blocks-check.py --log RUN/replay.log --dir RUN/blocks       # the files kept, on the machine
    deploy/ec2/blocks-check.py --log replay.log --keys keys.txt            # or a listing of them (S3: any line
                                                                           # naming SLOT.block counts)

`replay --live` says every few seconds `slot S: K blocks executed, ...`, K counted from the state it started from
(`state        slot N, bank hash ...`, said at each start). Between two such lines, K's growth is the number of
blocks executed in (the slot before, S]; each of them must be kept, as SLOT.block. A window with fewer files kept
than blocks executed is short: the blocks of some executed slots are not there. Slots with no block (skipped by
their leaders) are no matter: only the count is compared, never a slot asked for one by one.

Prints each hole (the short windows next to one another, with the slots in them that have no file), then a line
`blocks-check: ...`. Exits 1 if a block executed is missing, 2 if the log says nothing it can check.
"""
import argparse
import os
import re
import sys

EXECUTED = re.compile(r'^slot (\d+): (\d+) blocks executed')
START = re.compile(r'^state +slot (\d+), bank hash')
SAVED = re.compile(r'^state +saved at slot (\d+)')
BLOCK = re.compile(r'(?:^|/)(\d+)\.block\b')


def kept_slots(args):
    slots = set()
    if args.dir is not None:
        for name in os.listdir(args.dir):
            m = re.fullmatch(r'(\d+)\.block', name)
            if m:
                slots.add(int(m.group(1)))
    else:
        with open(args.keys, errors='replace') as f:
            for line in f:
                m = BLOCK.search(line)
                if m:
                    slots.add(int(m.group(1)))
    return slots


def windows(log):
    """(first, last, executed) for each window the log accounts for: `executed` blocks in slots first..last; and the
    slots of the states saved, and of those started from but the first, whose blocks were executed too (those after
    a run's last `blocks executed` line among them)."""
    out = []
    saved = set()
    starts = []
    prev_slot = None
    prev_count = 0
    with open(log, errors='replace') as f:
        for line in f:
            m = START.match(line)
            if m:
                prev_slot, prev_count = int(m.group(1)), 0
                starts.append(prev_slot)
                continue
            m = SAVED.match(line)
            if m:
                saved.add(int(m.group(1)))
                continue
            m = EXECUTED.match(line)
            if not m:
                continue
            slot, count = int(m.group(1)), int(m.group(2))
            if prev_slot is not None and count >= prev_count and slot >= prev_slot:
                if count > prev_count:
                    out.append((prev_slot + 1, slot, count - prev_count))
            # (a count that went down with no start said: a window that cannot be told; the next counts from here)
            prev_slot, prev_count = slot, count
    return out, saved | set(starts[1:])


def main():
    p = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    p.add_argument('--log', required=True, help="the run's replay.log")
    g = p.add_mutually_exclusive_group(required=True)
    g.add_argument('--dir', help='the directory of the block files kept')
    g.add_argument('--keys', help='a listing of the block files kept, one name or key a line')
    p.add_argument('--most', type=int, default=20, help='holes printed at most (default 20)')
    args = p.parse_args()

    kept = kept_slots(args)
    ws, musts = windows(args.log)
    if not ws:
        print('blocks-check: replay.log says no blocks executed: nothing to check')
        return 2
    executed = sum(w[2] for w in ws)
    short = [(a, b, n, sum(1 for s in range(a, b + 1) if s in kept)) for a, b, n in ws]
    short = [w for w in short if w[3] < w[2]]
    # (short windows next to one another, or with only slots with no file between them, are one hole)
    holes = []
    for a, b, n, k in short:
        if holes and all(s not in kept for s in range(holes[-1][1] + 1, a)):
            h = holes[-1]
            holes[-1] = (h[0], b, h[2] + n - k)
        else:
            holes.append((a, b, n - k))
    # (a saved state's block, executed, is kept too: one outside every hole is a hole of its own)
    for s in sorted(musts):
        if s not in kept and not any(a <= s <= b for a, b, _ in holes):
            holes.append((s, s, 1))
    holes.sort()
    missing = sum(h[2] for h in holes)
    for a, b, n in holes[:args.most]:
        gone = [s for s in range(a, b + 1) if s not in kept]
        runs = []
        for s in gone:
            if runs and runs[-1][1] == s - 1:
                runs[-1][1] = s
            else:
                runs.append([s, s])
        said = ', '.join(f'{x}' if x == y else f'{x}-{y}' for x, y in runs[:6]) + (' ...' if len(runs) > 6 else '')
        print(f'hole: slots {a}-{b}: {n} blocks executed and not kept (no file for {said})')
    if len(holes) > args.most:
        print(f'... and {len(holes) - args.most} more holes')
    first, last = ws[0][0], ws[-1][1]
    if missing:
        print(f'blocks-check: MISSING {missing} of the {executed} blocks executed in slots {first}-{last}, in {len(holes)} holes '
              f'({len(kept)} block files kept)')
        return 1
    print(f'blocks-check: every one of the {executed} blocks executed in slots {first}-{last} is kept ({len(kept)} block files)')
    return 0


if __name__ == '__main__':
    sys.exit(main())
