#!/usr/bin/env python3
"""Snapshot sweep fixture. 'stub snapshot ...' also serves tests/testbed.sh."""

import csv
import json
import os
from pathlib import Path
import shutil
import socket
import struct
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
FULL = 'snapshot-100-1111.tar.zst'
INCREMENTAL = 'incremental-snapshot-100-101-2222.tar.zst'


def stub(argv):
    assert argv.pop(0) == 'snapshot'
    if argv == ['--help']:
        print('  --file ARCHIVE\n  --incremental-file ARCHIVE\n  --accounts DIR\n'
              '  --decoders K\n  --frame-limit B\n  --one-process\n  --workers N    processes filing accounts (default 16)\n  --zstd libzstd')
        return
    store = Path(argv[argv.index('--accounts') + 1])
    updating = '--incremental-file' in argv
    archive = Path(argv[argv.index('--incremental-file' if updating else '--file') + 1])
    assert archive.is_file()
    if updating:
        assert json.loads((store / 'state.json').read_text())['slot'] == 100
    else:
        store.mkdir(exist_ok=True)
        assert not list(store.iterdir())
    flags = [x for x in argv if x not in ('--accounts', '--file', '--incremental-file', str(store), str(archive))]
    fault = os.getenv('TESTBED_SNAPSHOT_FAULT') if flags else ''
    lattice = '2222' if updating else '1111'
    if fault == 'lattice':
        lattice = '3333'
    seed = 0 if not flags else 1  # independent full loads draw their own seed
    slot = 101 if updating else 100
    state = dict(format=2, seed=seed.to_bytes(8, 'little').hex(), shards=1, slot=slot, hash=lattice)
    (store / 'state.json').write_text(json.dumps(state))
    (store / 'manifest.bin').write_bytes(b'incremental' if updating else b'full')
    (store / 'status_cache.bin').write_bytes(b'status')
    log = bytearray(256)
    for key, offset in [(8, 0), (16, 128)]:
        struct.pack_into('<Q', log, offset, key)
    if fault == ('incremental-data' if updating else 'full-data'):
        log[100] = 9  # no change to state.json or the reported lattice hash
    (store / 'accounts-00.bin').write_bytes(log)
    index = bytearray(16 * 8)
    for key, offset in [(8, 0), (16, 128)]:
        pos = (((key ^ seed) * 0x9E3779B97F4A7C15) & ((1 << 64) - 1)) >> 61
        while struct.unpack_from('<Q', index, pos * 16)[0]:
            pos = (pos + 1) % 8
        if key == 16 and fault == 'index':
            offset = 0
        struct.pack_into('<QQ', index, pos * 16, key, offset)
    (store / 'index-00.bin').write_bytes(index)
    print(f'lattice hash {lattice}, from every account')
    print("             = the manifest's, all 2048 bytes")
    print(f"result       {'applied, ' if updating else ''}verified and stored in 0.1 s")


if len(sys.argv) > 1 and sys.argv[1] in ('snapshot', 'stub'):
    stub(sys.argv[2:] if sys.argv[1] == 'stub' else sys.argv[1:])
    sys.exit(0)

sys.path.insert(0, str(ROOT / 'deploy/ec2'))
from testbed_snapshot import find_archives, index_signature, run_snapshots, snapshot_cells


def refused(reason, action):
    try:
        action()
    except ValueError as exc:
        assert reason in str(exc), (reason, str(exc))
    else:
        raise AssertionError(f'expected error containing {reason!r}')


def test(root):
    archive = root / 'archive'
    archive.mkdir()
    (archive / FULL).touch()
    refused('incremental', lambda: find_archives(root))
    (archive / INCREMENTAL).touch()
    assert find_archives(root) == (archive / FULL, archive / INCREMENTAL)
    extra = archive / 'incremental-snapshot-100-102-3333.tar.zst'
    extra.touch()
    refused('incremental', lambda: find_archives(root))
    extra.unlink()
    opts = {'--file', '--accounts', '--incremental-file', '--zstd', '--decoders', '--frame-limit', '--one-process'}
    opts = dict.fromkeys(opts, '')
    opts['--workers'] = 'N       processes filing accounts (default 16)'
    cells = snapshot_cells(opts)
    assert cells[0] == [] and len(cells) == 12
    assert {tuple(flags) for flags in cells[1:-3]} == {
        tuple(['--zstd', zstd] + ([] if k is None else ['--decoders', str(k)]))
        for zstd in ('lean', 'libzstd') for k in (None, 4, 8, 16)}
    assert cells[-3] == ['--workers', '16']
    assert cells[-2] == ['--one-process']
    assert cells[-1] == ['--decoders', '4', '--frame-limit', '1']
    assert snapshot_cells({k: v for k, v in opts.items() if k != '--zstd'}) == [[], ['--decoders', '4'], ['--decoders', '8'],
                                                  ['--decoders', '16'], *cells[-3:]]
    opts['--workers'] = 'N     worker count'
    assert all('--workers' not in flags for flags in snapshot_cells(opts))
    # Two equal keys whose home is the last bucket probe across the wrap.
    idx = root / 'index.bin'
    table = bytearray(8 * 16)
    key = 8  # floor(((8 * golden ratio) % 2^64) / 2^61) == 7
    struct.pack_into('<QQ', table, 7*16, key, 0)
    struct.pack_into('<QQ', table, 0, key, 128)
    idx.write_bytes(table)
    index_signature(idx, 0)
    table[:16], table[16:32] = bytes(16), table[:16]
    idx.write_bytes(table)
    refused('unreachable', lambda: index_signature(idx, 0))

    # CPU tracing requires Linux. Substitute only the tracer in this unit
    # fixture. tests/testbed.sh exercises the real tracer around the same stub.
    import testbed_snapshot as module
    tracer = root / 'tracer.py'
    tracer.write_text("import subprocess,sys\n"
                      "rc=subprocess.run(sys.argv[3:]).returncode\n"
                      "open(sys.argv[1],'w').write('pid\\tppid\\tcomm\\tuser_s\\tsys_s\\tmax_rss_kib\\n1\\t0\\tsnapshot\\t0.5\\t0.3\\t100\\n2\\t1\\tdecoder\\t0.1\\t0.2\\t50\\n')\n"
                      "sys.exit(rc)\n")
    module.TRACER = tracer
    binary = Path(__file__).resolve()
    for fault, reason, expected_rows in [('', '', 24), ('full-data', 'accounts-00.bin', 3),
                                         ('incremental-data', 'accounts-00.bin', 4), ('lattice', 'lattice hash', 3),
                                         ('index', 'index-00.bin', 3)]:
        out = root / (fault or 'good')
        out.mkdir()
        os.environ['TESTBED_SNAPSHOT_FAULT'] = fault
        def run():
            run_snapshots(binary, root, out, cells)
        if reason:
            refused(reason, run)
        else:
            run()
        with (out / 'snapshots.tsv').open() as stream:
            rows = list(csv.DictReader(stream, delimiter='\t'))
        assert len(rows) == expected_rows, (fault, rows)
        assert all(float(row['elapsed_s']) > 0 and float(row['user_s']) == 0.6
                   and float(row['sys_s']) == 0.5 and row['max_rss_kib'] == '100' for row in rows)
        assert [row['stage'] for row in rows] == ['full', 'incremental'] * (len(rows)//2) + (['full'] if len(rows)%2 else [])
        assert all(row['status'] == 'ok' for row in (rows[:-1] if fault else rows))
        assert not list(out.glob('store-*'))


def real_pair(binary, root):
    if {name for _, name in socket.if_nameindex()} != {'lo'}:
        raise ValueError('run the real snapshot fixture inside the loopback-only test namespace')
    data = ROOT / 'tests/snapshots/incremental'
    archive = root / 'archive'
    archive.mkdir()
    for pattern in ('snapshot-520-*.tar.zst', 'incremental-snapshot-520-736-*.tar.zst'):
        src, = data.glob(pattern)
        shutil.copyfile(src, archive / src.name)
    out = root / 'reports'
    out.mkdir()
    run_snapshots(binary, root, out, [[], ['--decoders', '4']])
    with (out / 'snapshots.tsv').open() as stream:
        rows = list(csv.DictReader(stream, delimiter='\t'))
    assert [r['status'] for r in rows] == ['ok'] * 4
    assert rows[0]['lattice_hash'] == rows[2]['lattice_hash'] != rows[1]['lattice_hash'] == rows[3]['lattice_hash']
    print('full 520 and incremental 736 match across independently seeded stores')


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as tmp:
        if len(sys.argv) == 3 and sys.argv[1] == '--binary':
            real_pair(Path(sys.argv[2]).resolve(strict=True), Path(tmp))
        else:
            assert len(sys.argv) == 1
            test(Path(tmp))
    print('snapshot sweep passed')
