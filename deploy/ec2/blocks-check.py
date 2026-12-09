#!/usr/bin/env python3
"""Whether a run kept every block it executed: replay.log's executed blocks against the block files kept.

    deploy/ec2/blocks-check.py --log RUN/replay.log --dir RUN/blocks       # the files kept, on the machine
    deploy/ec2/blocks-check.py --log replay.log --keys keys.txt            # or a listing of them (S3: any line
                                                                           # naming SLOT.block counts)

`replay --live` says every few seconds `slot S: K blocks executed, ...`: S the last block made final, K the blocks
made final since the state it started from (`state        slot N, bank hash ...`, said at each start). Between two
such lines, K's growth is the number of blocks made final in (the slot before, S]; each of them must be kept, as
SLOT.block, and S's among them.

With --timing it also says `timing: slot N: new bank ...` once for each block it executes, and `slot N: executed,
but not on the chain made final: dropped` for one executed ahead on a fork that lost. The slots executed and not
dropped are then the blocks made final, one by one: where they are as many as K's growth in a window, each is
asked for by its slot, and so are those after the last such line up to a state saved (or started from) above it.
Elsewhere only the count can be compared: a window with fewer files kept than blocks made final is short, but a
file kept for a slot of a fork that lost could stand in for a block missing, which the last line says.

Prints each hole (the short windows next to one another, with the slots in them that have no file), then a line
`blocks-check: ...`. Exits 1 if a block executed is missing, 2 if the log says nothing it can check (no count of
blocks executed, and no block named: a state saved, or one executed with --timing).
"""
import argparse
import bisect
import os
import re
import sys
from collections import Counter

EXECUTED = re.compile(r'^slot (\d+): (\d+) blocks executed')
START = re.compile(r'^state +slot (\d+), bank hash')
SAVED = re.compile(r'^state +saved at slot (\d+)')
BLOCK = re.compile(r'(?:^|/)(\d+)\.block\b')
TIMED = re.compile(r'^timing: slot (\d+): new bank')
DROPPED = re.compile(r'^slot (\d+): executed, but not on the chain made final')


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
    """(first, last, executed) for each window the log accounts for: `executed` blocks made final in slots
    first..last; (first, last) after each run's last such line, up to the state it saved, or that the next run
    started from, above it; the slots of the states saved, of those started from but the first, and of every
    window's last (each a block made final); and the slots executed and not dropped (with --timing, else none)."""
    out = []
    tails = []
    saved = set()
    starts = []
    timed = Counter()
    dropped = Counter()
    prev_slot = None
    prev_count = 0
    seg_saved = 0
    with open(log, errors='replace') as f:
        for line in f:
            m = TIMED.match(line)
            if m:
                timed[int(m.group(1))] += 1
                continue
            m = DROPPED.match(line)
            if m:
                dropped[int(m.group(1))] += 1
                continue
            m = START.match(line)
            if m:
                slot = int(m.group(1))
                # (the run before ended at the state this one starts from, or one it saved: its last blocks)
                if prev_slot is not None and max(seg_saved, slot) > prev_slot:
                    tails.append((prev_slot + 1, max(seg_saved, slot)))
                prev_slot, prev_count, seg_saved = slot, 0, 0
                starts.append(slot)
                continue
            m = SAVED.match(line)
            if m:
                saved.add(int(m.group(1)))
                seg_saved = max(seg_saved, int(m.group(1)))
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
    if prev_slot is not None and seg_saved > prev_slot:
        tails.append((prev_slot + 1, seg_saved))
    final = sorted(s for s, n in timed.items() if n > dropped[s])
    # (a start from the first's slot again, after a run that saved nothing, is the snapshot's: no block executed)
    restarts = {s for s in starts[1:] if s != starts[0]}
    return out, tails, saved | restarts | {b for _, b, _ in out}, final


def within(final, a, b):
    """The slots of `final` (sorted) in a..b."""
    return final[bisect.bisect_left(final, a):bisect.bisect_right(final, b)]


def main():
    p = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    p.add_argument('--log', required=True, help="the run's replay.log")
    g = p.add_mutually_exclusive_group(required=True)
    g.add_argument('--dir', help='the directory of the block files kept')
    g.add_argument('--keys', help='a listing of the block files kept, one name or key a line')
    p.add_argument('--most', type=int, default=20, help='holes printed at most (default 20)')
    args = p.parse_args()

    kept = kept_slots(args)
    ws, tails, musts, final = windows(args.log)
    named_after = [s for a, b in tails for s in within(final, a, b)]
    # (with no count said yet, a run that stopped early: the blocks it names, a state saved and those it timed after
    # its start, are still each to be kept)
    if ws:
        executed = sum(w[2] for w in ws)
        first, last = ws[0][0], ws[-1][1]
    else:
        named = sorted(set(named_after) | musts)
        if not named:
            print('blocks-check: replay.log says no blocks executed: nothing to check')
            return 2
        executed = len(named)
        first, last = named[0], named[-1]
    # each window's blocks by slot, where the log names as many as it counts; else by count only
    by_slot = []
    counted = []
    for a, b, n in ws:
        t = within(final, a, b)
        if len(t) == n:
            by_slot.extend(t)
        else:
            counted.append((a, b, n))
    short = [(a, b, n, sum(1 for s in range(a, b + 1) if s in kept)) for a, b, n in counted]
    short = [w for w in short if w[3] < w[2]]
    # (short windows next to one another, or with only slots with no file between them, are one hole)
    holes = []
    for a, b, n, k in short:
        if holes and all(s not in kept for s in range(holes[-1][1] + 1, a)):
            h = holes[-1]
            holes[-1] = (h[0], b, h[2] + n - k)
        else:
            holes.append((a, b, n - k))
    # (a block named by its slot and not kept is a hole of its own, as is a block made final that the log names
    # (a saved state's, a window's last) outside every hole)
    for s in sorted(set(by_slot) | set(named_after) | musts):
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
    if missing:
        print(f'blocks-check: MISSING {missing} of the {executed} blocks executed in slots {first}-{last}, in {len(holes)} holes '
              f'({len(kept)} block files kept)')
        return 1
    how = []
    if by_slot:
        how.append(f'{len(by_slot)} of them by slot')
    if counted:
        how.append(f'{sum(w[2] for w in counted)} by count only, the log not naming each (a file kept for a slot of a fork '
                   f'that lost could stand in for a block missing there)')
    unnamed = [(a, b) for a, b in tails if not within(final, a, b)]
    if unnamed:
        how.append('after the last count, up to a state saved, only that state\'s block (the log names none of the others: '
                   + ', '.join(f'slots {a}-{b}' for a, b in unnamed[:3]) + (' ...' if len(unnamed) > 3 else '') + ')')
    if not ws:
        how.append('no count said yet: only the blocks the log names')
    print(f'blocks-check: every one of the {executed} blocks executed in slots {first}-{last} is kept ({len(kept)} block files): '
          + '; '.join(how))
    return 0


if __name__ == '__main__':
    sys.exit(main())
