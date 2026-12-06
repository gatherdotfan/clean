#!/usr/bin/env python3
"""Times the client's local workloads, offline: deploy/ec2/step1-offline.sh runs it.

  python3 deploy/ec2/bench.py REPS OUT.jsonl WORK_DIR

Run from the repository root after `make`. Each workload runs directly with an argument list and the
repository as its working directory; "{W}" is WORK_DIR (scratch space for account stores) and "{rep}" the
repetition. A snapshot load's store is removed before each run, untimed: one left in WORK_DIR by an earlier
invocation would be refused (a store is not loaded over without --replace), and the time measured a failure's.
A run is ok when its output contains the expected text. Each record of OUT.jsonl:
name, rep, wall, user, sys (seconds), maxrss_kib (the largest of any run so far), rc, ok, tail (the last 400 bytes of output).
At the end it prints the median wall time of each workload.
"""
import json
import os
import resource
import shutil
import statistics
import subprocess
import sys
import time

SNAP = "tests/snapshots/snapshot-1200-9r67SHZcBSFAZhBiAw2cgPsB5TsArx9nHqasU2regDhs.tar.zst"

# (name, argument list, expected text, store to remove before each run). The workloads match the VM
# benchmark of 2026-12-03, so the numbers can be set side by side.
WORKLOADS = [
    ("block", ["build/leansol", "block", "--file", "tests/blocks/mainnet-474319150.block"],
     "203 signatures, all valid", None),
    ("snapshot_w4", ["build/leansol", "snapshot", "--file", SNAP, "--accounts", "{W}/snap-{rep}-w4",
                     "--workers", "4"], "= the hash the snapshot is named after", "{W}/snap-{rep}-w4"),
    ("snapshot_w16", ["build/leansol", "snapshot", "--file", SNAP, "--accounts", "{W}/snap-{rep}-w16",
                      "--workers", "16"], "= the hash the snapshot is named after", "{W}/snap-{rep}-w16"),
    ("snapshot_w1", ["build/leansol", "snapshot", "--file", SNAP, "--accounts", "{W}/snap-{rep}-w1",
                     "--workers", "1"], "= the hash the snapshot is named after", "{W}/snap-{rep}-w1"),
    ("account_lookup_x10", ["build/leansol", "account", "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA",
                            "--accounts", "{W}/acct"], "lamports     1141440", None),
    ("tx_example", ["sh", "examples/transaction.sh"], "fee          5,120 lamports", None),
    ("amm_example", ["sh", "examples/amm.sh"], "4,690 of 200,000", None),
]


def run_one(cmd, expect, calls):
    outputs = []
    rc = 0
    ok = True
    r0 = resource.getrusage(resource.RUSAGE_CHILDREN)
    t0 = time.perf_counter()
    for _ in range(calls):
        try:
            p = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        except OSError as error:
            status = 127 if isinstance(error, FileNotFoundError) else 126
            output = f"{error}\n"
        else:
            status = p.returncode
            output = p.stdout.decode(errors="replace")
        outputs.append(output)
        if status:
            rc = status
        if status or expect not in output:
            ok = False
    t1 = time.perf_counter()
    r1 = resource.getrusage(resource.RUSAGE_CHILDREN)
    return (t1 - t0, r1.ru_utime - r0.ru_utime, r1.ru_stime - r0.ru_stime, r1.ru_maxrss,
            rc, "".join(outputs), ok)


def main():
    reps, out, work = int(sys.argv[1]), sys.argv[2], sys.argv[3]
    os.makedirs(work, exist_ok=True)
    # The account lookups need a store: load the test snapshot into one first (not timed).
    acct = os.path.join(work, "acct")
    if not os.path.isdir(acct):
        subprocess.run(["build/leansol", "snapshot", "--file", SNAP, "--accounts", acct, "--workers", "4"],
                       check=True, stdout=subprocess.DEVNULL)
    all_ok = True
    walls = {}
    with open(out, "a") as f:
        for name, tmpl, expect, store in WORKLOADS:
            calls = 10 if name == "account_lookup_x10" else 1
            for rep in range(reps):
                if store:
                    shutil.rmtree(store.format(W=work, rep=rep), ignore_errors=True)
                args = [arg.format(W=work, rep=rep) for arg in tmpl]
                wall, user, sys_, rss, rc, so, ok = run_one(args, expect, calls)
                all_ok = all_ok and ok
                f.write(json.dumps(dict(name=name, rep=rep, wall=wall, user=user, sys=sys_,
                                        maxrss_kib=rss, rc=rc, ok=ok, tail=so[-400:])) + "\n")
                f.flush()
                print(f"{name:20s} rep{rep} wall={wall:8.3f}s user={user:8.3f}s rc={rc} ok={ok}",
                      flush=True)
                if ok:
                    walls.setdefault(name, []).append(wall)
    print("\nmedian wall time of the runs that were ok:")
    for name, *_ in WORKLOADS:
        w = walls.get(name, [])
        print(f"  {name:20s} " + (f"{statistics.median(w):8.3f}s  ({len(w)}/{reps} ok)" if w
                                    else f"   none ok (0/{reps})"))

    return 0 if all_ok else 1


if __name__ == "__main__":
    sys.exit(main())
