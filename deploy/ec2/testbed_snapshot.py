"""Offline full and incremental snapshot cells for the run-4 test bed."""

import csv
import hashlib
import json
from pathlib import Path
import re
import shlex
import struct
import subprocess
import sys
import tempfile
import time

TRACER = Path(__file__).with_name('replay-cpu.py')
ARCHIVE_HASH = r'[1-9A-HJ-NP-Za-km-z]+'
ENTRY = struct.Struct('<QQ')
MASK64 = (1 << 64) - 1
COLUMNS = ['cell', 'stage', 'flags', 'status', 'lattice_hash', 'elapsed_s', 'user_s', 'sys_s', 'max_rss_kib']


def validate_pair(full_name, incremental_name):
    base = re.fullmatch(rf'snapshot-([0-9]+)-{ARCHIVE_HASH}\.tar\.zst', full_name)
    delta = re.fullmatch(rf'incremental-snapshot-([0-9]+)-([0-9]+)-{ARCHIVE_HASH}\.tar\.zst', incremental_name)
    if not base or not delta or base[1] != delta[1] or int(delta[2]) <= int(base[1]):
        raise ValueError(f'incompatible snapshot archive pair: {full_name}, {incremental_name}')


def find_archives(source):
    archive = source / 'archive'
    full = sorted(archive.glob('snapshot-*.tar.zst'))
    incremental = sorted(archive.glob('incremental-snapshot-*.tar.zst'))
    if len(full) != 1 or not full[0].is_file():
        raise ValueError(f'expected one full snapshot in {archive}, found {len(full)}')
    if len(incremental) != 1 or not incremental[0].is_file():
        raise ValueError(f'expected one incremental snapshot in {archive}, found {len(incremental)}')
    validate_pair(full[0].name, incremental[0].name)
    return full[0], incremental[0]


def snapshot_cells(options):
    for option in ('--accounts', '--file', '--incremental-file'):
        if option not in options:
            raise ValueError(f'snapshot help lacks required option {option}')
    cells = [[]]  # baseline uses the binary defaults even when --zstd is supported
    engines = [['--zstd', value] for value in ('lean', 'libzstd')] if '--zstd' in options else [[]]
    decoders = [['--decoders', value] for value in ('4', '8', '16')] if '--decoders' in options else []
    for engine in engines:
        for decoder in [[]] + decoders:
            if engine or decoder:
                cells.append(engine + decoder)
    # A different worker count would repartition every shard on disk. Exercise the
    # advertised default to retain a byte-comparable layout. An unknown default
    # leaves --workers uncovered so the caller's coverage check reports it.
    if '--workers' in options:
        default = re.search(r'\bdefault:?\s+(\d+)\b', options['--workers'])
        if default and 1 <= int(default[1]) <= 64:
            cells.append(['--workers', default[1]])
    if '--one-process' in options:
        cells.append(['--one-process'])
    if decoders and '--frame-limit' in options:
        cells.append(['--decoders', '4', '--frame-limit', '1'])
    return cells


def index_signature(path, seed):
    """Fingerprint a seeded Accounts.Shard by its searchable (key, log offset) entries."""
    size = path.stat().st_size
    buckets = size // ENTRY.size
    if buckets < 2 or buckets & (buckets - 1) or size != buckets * ENTRY.size:
        raise ValueError(f'invalid bucket count in {path.name}')
    mask = buckets - 1
    shift = 64 - mask.bit_length()
    chunk = 1 << 20
    count, total = 0, 0
    with path.open('rb') as index:
        # Seed the empty-bucket boundary for a cluster spanning the end of the table.
        end = size
        last_empty = None
        while end and last_empty is None:
            start = max(0, end - chunk)
            index.seek(start)
            tail = index.read(end - start)
            for i in range(len(tail) - ENTRY.size, -1, -ENTRY.size):
                if ENTRY.unpack_from(tail, i)[0] == 0:
                    last_empty = (start + i) // ENTRY.size - buckets
                    break
            end = start
        if last_empty is None:
            raise ValueError(f'no empty bucket in {path.name}')
        index.seek(0)
        position = 0
        while block := index.read(chunk):
            for key, offset in ENTRY.iter_unpack(block):
                if not key:
                    last_empty = position
                else:
                    # Accounts.Shard.home followed by linear probing stops at the first empty bucket.
                    home = (((key ^ seed) * 0x9E3779B97F4A7C15) & MASK64) >> shift
                    if ((position - home) & mask) >= position - last_empty:
                        raise ValueError(f'unreachable entry in {path.name} at bucket {position}')
                    # Different full loads choose different seeds and permute the buckets.
                    # Sum SHA-256(entry) modulo 2^256 to retain multiplicity without sorting
                    # the mainnet index or holding it in memory. All reads are sequential.
                    total += int.from_bytes(hashlib.sha256(ENTRY.pack(key, offset)).digest(), 'big')
                    count += 1
                position += 1
    return (size, count, total % (1 << 256))


def store_signature(store, lattice):
    state = json.loads((store / 'state.json').read_text())
    if not lattice or state.get('hash') != lattice:
        raise ValueError('verified lattice hash differs from state.json')
    seed = state.pop('seed', '')
    shards = state.get('shards')
    if (state.get('format') != 2 or not isinstance(shards, int) or not 1 <= shards <= 64
            or not isinstance(seed, str) or not re.fullmatch('[a-fA-F0-9]{16}', seed)):
        raise ValueError('invalid format, shards or seed in state.json')
    seed = int.from_bytes(bytes.fromhex(seed), 'little')
    signature = {'state.json': state}
    indices = {f'index-{i:02}.bin' for i in range(shards)}
    required = indices | {f'accounts-{i:02}.bin' for i in range(shards)} | {'manifest.bin', 'status_cache.bin'}
    for path in sorted(store.rglob('*')):
        name = path.relative_to(store).as_posix()
        if path.is_dir() or name == 'state.json':
            continue
        if name in indices:
            signature[name] = index_signature(path, seed)
        else:
            digest = hashlib.sha256()
            with path.open('rb') as source:
                while data := source.read(4 << 20):
                    digest.update(data)
            signature[name] = digest.hexdigest()
    missing = required - signature.keys()
    if missing:
        raise ValueError(f'store is missing {", ".join(sorted(missing))}')
    return signature


def run_snapshots(binary, source, out, cells):
    full, incremental = find_archives(source)
    baselines = {}
    with (out / 'snapshots.tsv').open('x') as table:
        writer = csv.DictWriter(table, fieldnames=COLUMNS, delimiter='\t', lineterminator='\n')
        writer.writeheader()
        for number, flags in enumerate(cells, start=1):
            cell = out / f'snapshot-{number:03d}'
            cell.mkdir()
            with tempfile.TemporaryDirectory(prefix='store-', dir=out) as tmp:
                store = Path(tmp)
                for stage, archive, option in [('full', full, '--file'), ('incremental', incremental, '--incremental-file')]:
                    log = cell / f'{stage}.log'
                    cpu = cell / f'{stage}.cpu.tsv'
                    argv = [binary, 'snapshot', option, archive, '--accounts', store, *flags]
                    row = dict(cell=number, stage=stage, flags=shlex.join(flags), status='ok')
                    try:
                        with log.open('x') as output:
                            start = time.monotonic()
                            result = subprocess.run([sys.executable, TRACER, cpu, '--', *argv],
                                                    stdout=output, stderr=subprocess.STDOUT)
                            row['elapsed_s'] = f'{time.monotonic()-start:.6f}'
                        with cpu.open() as stream:
                            processes = list(csv.DictReader(stream, delimiter='\t'))
                        if not processes:
                            raise ValueError('missing per-process accounting')
                        row['user_s'] = f'{sum(float(p["user_s"]) for p in processes):.6f}'
                        row['sys_s'] = f'{sum(float(p["sys_s"]) for p in processes):.6f}'
                        row['max_rss_kib'] = max(int(p['max_rss_kib']) for p in processes)
                        if result.returncode:
                            raise ValueError(f'snapshot exited {result.returncode} (see {log})')
                        text = log.read_text()
                        verified = 'applied, verified' if stage == 'incremental' else 'verified'
                        lattice = re.search(rf'^lattice hash ({ARCHIVE_HASH}), from every account', text, re.M)
                        if (not lattice or not re.search(rf'^result +{verified} and stored in ', text, re.M)
                                or not re.search(r"^ += the manifest's, all 2048 bytes$", text, re.M)):
                            raise ValueError(f'missing verified lattice hash or result in {log}')
                        row['lattice_hash'] = lattice[1]
                        if stage in baselines and lattice[1] != baselines[stage][0]:
                            raise ValueError('lattice hash differs from default load')
                        signature = store_signature(store, lattice[1])
                        if stage not in baselines:
                            baselines[stage] = (lattice[1], signature)
                        else:
                            original = baselines[stage][1]
                            for name in sorted(original.keys() | signature.keys()):
                                if original.get(name) != signature.get(name):
                                    raise ValueError(f'{name} differs from default load')
                    except (ValueError, KeyError, OSError) as exc:
                        row['status'] = str(exc)
                        raise ValueError(f'snapshot cell {number}, {stage}: {exc}') from exc
                    finally:
                        writer.writerow(row)
                        table.flush()
