#!/usr/bin/env python3
"""Where a slot's time goes on the local cluster (deploy/local/cluster.sh), from the logs of a run started with
NODE_ARGS=--trace-blocks REPLAY_ARGS=--timing VOTE_ARGS=--timing:

  deploy/local/latency.py DATA/run [--since-slot N] [--until-slot N] [--json FILE]

* The vote path, for each block another validator made: its last shred (the block whole at the node), verified,
  saved to the spool, found there by the executor, executed (bank hash), told to the vote service, the vote
  decided, recorded on disk, signed, sent. Times are the monotonic microseconds all three processes print.
* The same for Agave on the blocks this client made, from Agave's own log (its clock): the slot full in its
  blockstore, its bank frozen, its notarize vote.
* The leader path, for each slot this client led: transactions held and ordered, the first and last shreds
  out, where the time between went (waiting for transactions, ordering, cost checks, executing, shreds), and
  whether its last shred left before the slot's end; whether Agave voted for it and it became final.
* Agave's leader slots, from its log: transactions (signatures) a block, and its broadcast times.

Only reads logs; prints tables.
"""
import calendar
import json
import re
import sys
from datetime import datetime


def pct(xs, p):
    if not xs:
        return float("nan")
    xs = sorted(xs)
    k = min(len(xs) - 1, max(0, int(round(p / 100 * (len(xs) - 1)))))
    return xs[k]


def row(name, xs, unit=1000.0):
    xs = [x / unit for x in xs]
    if not xs:
        return f"  {name:<34} {'-':>8}"
    return f"  {name:<34} {len(xs):>6} {pct(xs, 50):>9.2f} {pct(xs, 90):>9.2f} {pct(xs, 99):>9.2f} {max(xs):>9.2f} {sum(xs) / len(xs):>9.2f}"


HEAD = f"  {'stage (ms)':<34} {'n':>6} {'p50':>9} {'p90':>9} {'p99':>9} {'max':>9} {'mean':>9}"


def wall(line):
    m = re.match(r"\[(\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d)\.(\d+)Z", line)
    if not m:
        return None
    t = calendar.timegm(datetime.strptime(m.group(1), "%Y-%m-%dT%H:%M:%S").timetuple())
    return t * 1e6 + int(m.group(2)[:6].ljust(6, "0"))


def main():
    args = sys.argv[1:]
    if not args:
        print(__doc__)
        sys.exit(1)
    d = args[0]
    lo = int(args[args.index("--since-slot") + 1]) if "--since-slot" in args else 0
    hi = int(args[args.index("--until-slot") + 1]) if "--until-slot" in args else 1 << 62
    # (--phase NAME: only the slots whose times fall in a phase the session noted, `phase NAME ... mono T` to the
    # next such line; the first phase, before any, is `idle`)
    tlo, thi = 0, 1 << 62
    if "--phase" in args:
        want = args[args.index("--phase") + 1]
        # (idle begins --settle seconds, default 150, after the session's clocks line: the cluster's start and the
        # client's catch-up are not steady state)
        settle = int(args[args.index("--settle") + 1]) if "--settle" in args else 150
        marks = [("idle", 0)]
        for line in open(f"{d}/../session.log"):
            m = re.match(r"clocks (\d+) (\d+)", line)
            if m:
                marks[0] = ("idle", int(m.group(2)) + settle * 1000000)
            m = re.match(r"phase (\w+) .* mono (\d+)", line)
            if m:
                marks.append((m.group(1), int(m.group(2))))
        for k, (name, t) in enumerate(marks):
            if name == want:
                tlo = t
                thi = marks[k + 1][1] if k + 1 < len(marks) else 1 << 62
    out = {}

    node, rep, vote, led = {}, {}, {}, {}
    for line in open(f"{d}/node.log", errors="replace"):
        m = re.match(r"trace: slot (\d+): first shred (\d+), whole (\d+), verified (\d+), saved (\d+), (\d+) data shreds", line)
        if m:
            s = int(m.group(1))
            node[s] = dict(first=int(m.group(2)), whole=int(m.group(3)), verified=int(m.group(4)), saved=int(m.group(5)), shreds=int(m.group(6)))
    for line in open(f"{d}/replay.log", errors="replace"):
        m = re.match(r"timing: slot (\d+): found (\d+)", line)
        if m:
            rep.setdefault(int(m.group(1)), {}).setdefault("found", int(m.group(2)))
            continue
        m = re.match(r"timing: slot (\d+): executed from (\d+) to (\d+), told (\d+), (\w+)", line)
        if m:
            r = rep.setdefault(int(m.group(1)), {})
            r.update(start=int(m.group(2)), end=int(m.group(3)), told=int(m.group(4)), how=m.group(5))
            continue
        m = re.match(r"slot (\d+): led, block (\w+) on slot (\d+), (\d+) of (\d+) transactions, .*?, (\d+) shreds, bank hash \w+ · (\d+) ms", line)
        if m:
            l = led.setdefault(int(m.group(1)), {})
            l.update(id=m.group(2), parent=int(m.group(3)), txs=int(m.group(4)), offered=int(m.group(5)), shreds=int(m.group(6)), took=int(m.group(7)))
            continue
        m = re.match(r"timing: slot (\d+): as its leader: (\d+) transactions held, ordered in (\d+) ms; started at (\d+)", line)
        if m:
            led.setdefault(int(m.group(1)), {}).update(held=int(m.group(2)), ordered=int(m.group(3)), began=int(m.group(4)))
            continue
        m = re.match(r"timing: slot (\d+): shreds at (\d+): (\d+) bytes, (\d+) shreds \(to (\d+)\), made in (\d+) us, sent in (\d+) us(, the last)?", line)
        if m:
            l = led.setdefault(int(m.group(1)), {})
            cuts = l.setdefault("cuts", [])
            cuts.append((int(m.group(2)), int(m.group(3)), int(m.group(4)), int(m.group(6)), int(m.group(7)), bool(m.group(8))))
            continue
        m = re.match(r"timing: slot (\d+): as its leader: (\d+) of (\d+) transactions in, (\d+) units \((\d+) passed over.*?; (\d+) after.*?\); (\d+) came during the slot, in (\d+) takes, (\d+) ms waiting for them; status cache (\d+) ms, ordering (\d+) ms, cost checks (\d+) ms, entries cut into shreds and sent (\d+) ms", line)
        if m:
            l = led.setdefault(int(m.group(1)), {})
            l.update(units=int(m.group(4)), passed=int(m.group(5)), refused=int(m.group(6)), came=int(m.group(7)), takes=int(m.group(8)),
                     waitMs=int(m.group(9)), cacheMs=int(m.group(10)), orderMs=int(m.group(11)), costMs=int(m.group(12)), flushMs=int(m.group(13)))
            continue
        m = re.match(r"timing: slot (\d+): new bank (\d+) ms, accounts read (\d+) ms, transactions run (\d+) ms, changes kept (\d+) ms, footer and closing (\d+) ms, lattice hash (\d+) ms", line)
        if m and int(m.group(1)) in led:
            led[int(m.group(1))].update(bankMs=int(m.group(2)), readMs=int(m.group(3)), runMs=int(m.group(4)), keepMs=int(m.group(5)), footerMs=int(m.group(6)), latticeMs=int(m.group(7)))
            continue
        m = re.match(r"timing: slot (\d+): led from (\d+) to (\d+), checked by (\d+); window began (\d+), deadline (\d+), (\w+)", line)
        if m:
            led.setdefault(int(m.group(1)), {}).update(leadFrom=int(m.group(2)), leadTo=int(m.group(3)), checked=int(m.group(4)),
                                                       window=int(m.group(5)), deadline=int(m.group(6)), real=m.group(7) == "real")
    for line in open(f"{d}/vote.log", errors="replace"):
        m = re.match(r"timing: slot (\d+): heard executed (\d+)", line)
        if m:
            vote.setdefault(int(m.group(1)), {}).setdefault("heard", int(m.group(2)))
            continue
        m = re.match(r"timing: slot (\d+): vote (\d+) decided (\d+), recorded (\d+), signed (\d+)", line)
        if m and m.group(2) == "1":
            v = vote.setdefault(int(m.group(1)), {})
            if "decided" not in v:
                v.update(decided=int(m.group(3)), recorded=int(m.group(4)), signed=int(m.group(5)))
            continue
        m = re.match(r"timing: slot (\d+): message 1 sent (\d+)", line)
        if m:
            vote.setdefault(int(m.group(1)), {}).setdefault("sent", int(m.group(2)))

    # ---- our vote path, on blocks we did not make
    stages = [("block streamed (first->last shred)", "first", "whole"), ("verify at the node", "whole", "verified"),
              ("save to the spool", "verified", "saved"), ("executor finds it (poll)", "saved", "found"),
              ("executor gets to it", "found", "start"), ("execute (bank hash)", "start", "end"),
              ("tell the vote service", "end", "heard"), ("vote decided", "heard", "decided"),
              ("record on disk (fsync)", "decided", "recorded"), ("sign (BLS)", "recorded", "signed"),
              ("outbox -> sent", "signed", "sent"), ("TOTAL last shred -> vote sent", "whole", "sent"),
              ("  of it: last shred -> executed", "whole", "end"), ("  of it: executed -> vote sent", "end", "sent")]
    joined = {}
    for s in node:
        if s < lo or s > hi or s in led or not (tlo <= node[s]["whole"] < thi):
            continue
        j = dict(node[s])
        j.update(rep.get(s, {}))
        j.update(vote.get(s, {}))
        joined[s] = j
    print(f"VOTE PATH (this client), blocks made by Agave, slots {min(joined) if joined else '-'}..{max(joined) if joined else '-'}")
    print(HEAD)
    res = {}
    for name, a, b in stages:
        xs = [j[b] - j[a] for j in joined.values() if a in j and b in j and j[b] >= j[a]]
        print(row(name, xs))
        res[name] = xs
    complete = [s for s, j in joined.items() if "whole" in j and "sent" in j]
    print(f"  blocks whole at the node: {len(joined)}, executed: {sum(1 for j in joined.values() if 'end' in j)}, notarize vote sent: {len(complete)}")
    out["vote"] = {k: [pct(v, 50), pct(v, 90), pct(v, 99), len(v)] for k, v in res.items()}

    # our own blocks: led -> told -> vote
    own = []
    for s, l in led.items():
        if lo <= s <= hi and s in vote and "sent" in vote[s] and "leadTo" in l and tlo <= l["leadTo"] < thi:
            own.append(vote[s]["sent"] - l["leadTo"])
    if own:
        print(row("own block: made -> vote sent", own))

    # ---- Agave's log
    agave = {}
    try:
        for line in open(f"{d}/agave-validator.log", errors="replace"):
            if "shred_insert_is_full" in line:
                m = re.search(r"shred_insert_is_full slot=(\d+)i", line)
                agave.setdefault(int(m.group(1)), {}).setdefault("full", wall(line))
            elif "bank frozen:" in line:
                m = re.search(r"bank frozen: (\d+) .*signature_count: (\d+)", line)
                if m:
                    agave.setdefault(int(m.group(1)), {}).update(frozen=wall(line), sigs=int(m.group(2)))
            elif "Voting notarize for" in line:
                m = re.search(r"Voting notarize for (\d+)", line)
                agave.setdefault(int(m.group(1)), {}).setdefault("notarize", wall(line))
            elif "Voting skip" in line or "voting skip" in line.lower():
                for m in re.finditer(r"(\d+)", line.split("kip", 1)[1][:80]):
                    agave.setdefault(int(m.group(1)), {}).setdefault("skip", wall(line))
                    break
            elif "Finalized Block" in line:
                m = re.search(r"Finalized Block \{ slot: (\d+)", line)
                agave.setdefault(int(m.group(1)), {})["final"] = True
            elif "new fork:" in line and "(leader)" in line:
                m = re.search(r"new fork:(\d+)", line)
                agave.setdefault(int(m.group(1)), {})["leader"] = True
            elif "broadcast-process-shreds-stats" in line:
                m = re.search(r"slot=(\d+)i shredding_time=(\d+)i .*num_data_shreds=(\d+)i num_coding_shreds=(\d+)i slot_broadcast_time=(\d+)i", line)
                if m:
                    a = agave.setdefault(int(m.group(1)), {})
                    a.update(broadcastUs=int(m.group(5)), shredUs=int(m.group(2)), shreds=int(m.group(3)) + int(m.group(4)))
            elif "cost_tracker_stats,is_leader=true" in line:
                m = re.search(r"bank_slot=(\d+)i block_cost=(\d+)i transaction_count=(\d+)i", line)
                if m:
                    agave.setdefault(int(m.group(1)), {}).update(cost=int(m.group(2)), txs=int(m.group(3)))
    except FileNotFoundError:
        pass
    ours = [s for s in led if lo <= s <= hi and led[s].get("real", True) and tlo <= led[s].get("leadFrom", 0) < thi]
    ag = [agave[s] for s in ours if s in agave]
    # (the offset from the monotonic µs of this client's lines to the wall clock of Agave's, if the run noted both)
    offset = None
    try:
        for line in open(f"{d}/../session.log"):
            if line.startswith("clocks "):
                real, mono = line.split()[1:3]
                offset = int(real) - int(mono)
    except FileNotFoundError:
        pass
    print(f"\nVOTE PATH (Agave), blocks made by this client (its clock)")
    print(HEAD)
    print(row("slot full -> bank frozen", [a["frozen"] - a["full"] for a in ag if "full" in a and "frozen" in a]))
    print(row("bank frozen -> notarize vote", [a["notarize"] - a["frozen"] for a in ag if "notarize" in a and "frozen" in a]))
    print(row("TOTAL slot full -> notarize vote", [a["notarize"] - a["full"] for a in ag if "notarize" in a and "full" in a]))
    if offset is not None:
        xs = []
        for s in ours:
            cuts = led[s].get("cuts", [])
            if cuts and "notarize" in agave.get(s, {}):
                xs.append(agave[s]["notarize"] - (cuts[-1][0] + cuts[-1][3] + cuts[-1][4] + offset))
        print(row("our last shred sent -> its vote", xs))
    agOwn = [a for s, a in agave.items() if lo <= s <= hi and a.get("leader") and (offset is None or tlo <= a.get("frozen", 0) - offset < thi)]
    print(row("own block: frozen -> notarize vote", [a["notarize"] - a["frozen"] for a in agOwn if "notarize" in a and "frozen" in a]))

    # ---- the leader path
    print(f"\nLEADER PATH (this client): {len(ours)} slots led")
    if ours:
        firsts, lasts, slack, held, txs, units, cols = [], [], [], [], [], {}, ["waitMs", "orderMs", "cacheMs", "costMs", "flushMs", "bankMs", "readMs", "runMs", "keepMs", "footerMs", "latticeMs"]
        for c in cols:
            units[c] = []
        made_ms, mk, sd, perSet = [], [], [], []
        late = 0
        for s in ours:
            l = led[s]
            cuts = l.get("cuts", [])
            if not cuts or "window" not in l:
                continue
            # the slot's start: the window's, plus 200 ms a slot before it in the window
            start = l["window"] + 200000 * (s % 4)
            end = start + 200000
            firsts.append(cuts[0][0] - start)
            lastOut = cuts[-1][0] + cuts[-1][3] + cuts[-1][4]
            lasts.append(lastOut - start)
            slack.append(end - lastOut)
            if lastOut > end:
                late += 1
            mk.append(sum(c[3] for c in cuts))
            perSet.extend(c[3] / (c[2] / 64) for c in cuts if c[2])
            sd.append(sum(c[4] for c in cuts))
            held.append(l.get("held", 0))
            txs.append(l.get("txs", 0))
            for c in cols:
                if c in l:
                    units[c].append(l[c] * 1000)
        print(HEAD)
        print(row("slot start -> first shred out", firsts))
        print(row("slot start -> last shred out", lasts))
        print(row("last shred out -> slot end (slack)", slack))
        print(row("shreds made + signed (all cuts)", mk))
        print(row("shreds sent (all cuts)", sd))
        print(row("shreds made per 64-shred set", perSet))
        names = dict(waitMs="waiting for TPU transactions", orderMs="ordering (priority)", cacheMs="status cache set",
                     costMs="cost checks (Costs.fits/add)", flushMs="entries -> shreds -> sent", bankMs="new bank",
                     readMs="accounts read", runMs="transactions run", keepMs="changes kept", footerMs="footer and closing",
                     latticeMs="lattice hash")
        for c in cols:
            print(row(names[c], units[c]))
        print(f"  transactions a block: p50 {pct(txs, 50)}, max {max(txs) if txs else 0}; held at the slot's start: p50 {pct(held, 50)}, max {max(held) if held else 0}")
        print(f"  last shred after the slot's end: {late} of {len(lasts)}")
        notar = sum(1 for s in ours if agave.get(s, {}).get("notarize"))
        fin = sum(1 for s in ours if agave.get(s, {}).get("final"))
        skip = sum(1 for s in ours if agave.get(s, {}).get("skip"))
        print(f"  Agave: voted notarize on {notar}, skip on {skip}, saw final {fin} of {len(ours)}")
        out["leader"] = dict(slots=len(ours), late=late, notarized=notar, final=fin, skipped=skip, txs=txs)

    # ---- Agave as leader
    agl = [(s, a) for s, a in agave.items() if lo <= s <= hi and a.get("leader") and "sigs" in a
           and (offset is None or tlo <= a.get("frozen", 0) - offset < thi)]
    if agl:
        sig = [a["sigs"] for _, a in agl]
        bt = [a["broadcastUs"] for _, a in agl if "broadcastUs" in a]
        print(f"\nAGAVE AS LEADER: {len(agl)} slots; signatures a block p50 {pct(sig, 50)}, p90 {pct(sig, 90)}, max {max(sig)}")
        print(HEAD)
        print(row("broadcast: slot_broadcast_time", bt))
        print(row("shredding time", [a["shredUs"] for _, a in agl if "shredUs" in a]))
        per = [a["shredUs"] / (a["shreds"] / 64) for _, a in agl if a.get("shreds")]
        print(row("shredding time per 64-shred set", per))
        txs = [a.get("txs", 0) for _, a in agl]
        cost = [a.get("cost", 0) for _, a in agl]
        print(f"  transactions a block (cost tracker): p50 {pct(txs, 50)}, p90 {pct(txs, 90)}, max {max(txs)}; block cost p50 {pct(cost, 50)}, max {max(cost)}")

    if "--json" in args:
        json.dump(out, open(args[args.index("--json") + 1], "w"))


if __name__ == "__main__":
    main()
