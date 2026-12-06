"""Plan the offline sweeps and compare their command lines with this binary's usage."""

from pathlib import Path
import re
import shlex
import sys

from testbed_replay import matrix
from testbed_snapshot import snapshot_cells

FLAG = r'--[a-z][a-z0-9-]*'
EXCLUSIONS = Path(__file__).with_name('testbed-excluded.txt')


def options(usage, command):
    definitions = {}
    synopsis = r'^(?:usage:\s*)?leansol ' + (r'(?=\[|\(|--)' if command == 'node' else command + r'\b')
    for line in usage.splitlines():
        if re.match(synopsis, line.strip()):
            for name in re.findall(FLAG, line):
                definitions.setdefault(name, '')
        # Parse declarations and their comma-separated aliases, never option names
        # mentioned in another command's example or in a flag's description.
        match = re.match(r'^\s*(' + FLAG + r')(?=\s|,|$)(.*)', line)
        if not match:
            continue
        name, rest = match.groups()
        definitions[name] = rest.lstrip()
        for alias in re.findall(r',\s*(' + FLAG + r')\b', re.split(r'\s{2,}', rest.strip(), 1)[0]):
            definitions[alias] = ''
    return definitions


def read_exclusions():
    entries = {}
    for line in EXCLUSIONS.read_text().splitlines():
        if line.strip() and not line.startswith('#'):
            flag, group, commands, reason = line.split(maxsplit=3)
            scopes = set(commands.split(','))
            if (not re.fullmatch(FLAG, flag) or flag in entries or
                    group not in ('never', 'live', 'plumbing', 'output') or
                    not scopes <= {'node', 'replay', 'snapshot'}):
                raise ValueError(f'invalid testbed exclusion: {line}')
            entries[flag] = group, scopes, reason
    return entries


def plan(usage, args):
    declared = {command: options(text, command) for command, text in usage.items()}
    exclusions = read_exclusions()
    replay = declared['replay']
    for required in ('--state', '--blocks', '--count', '--timing'):
        if required not in replay:
            raise ValueError(f'replay help lacks required option {required}')
    cells = {'replay': matrix(replay, args), 'snapshot': snapshot_cells(declared['snapshot'])}
    for flag in ('--zstd', '--decoders', '--frame-limit'):
        if flag not in declared['snapshot']:
            print(f'SKIP {flag}: absent from snapshot --help', file=sys.stderr)

    covered = {'replay': {'--state', '--blocks', '--count', '--timing'},
               'snapshot': {'--file', '--accounts', '--incremental-file'}}
    for command, plans in cells.items():
        for number, flags in enumerate(plans, 1):
            used = {arg for arg in flags if arg.startswith('--')}
            for flag in used:
                group = exclusions.get(flag, ('',))[0]
                argument_only = command == 'replay' and flag in ('--warm', '--certs-aside')
                if group == 'never' or group == 'live' and not argument_only:
                    raise ValueError(f'forbidden offline cell: {command} {flag}')
            covered[command].update(used)
            if args.dry_run:
                print(f'{command} cell {number}: {shlex.join(flags) or "(baseline)"}')
    if args.dry_run:
        print('Each replay cell uses --state, --blocks, --count and --timing; saved checkpoints use --resume.')
        print('Each snapshot cell uses --file then --incremental-file on the same fresh --accounts store.')

    print('Top-level node flags (information only)')
    for group in ('never', 'live', 'plumbing', 'output', 'unclassified'):
        flags = sorted(f for f in declared['node'] if exclusions.get(f, ('unclassified',))[0] == group)
        print(f'  {group}: {" ".join(flags) or "(none)"}')
    print('To test on the next live run')
    for flag, (group, scopes, reason) in sorted(exclusions.items()):
        if group == 'live':
            commands = sorted(c for c in scopes if flag in declared[c])
            where = ', '.join(commands) or 'not advertised by this build'
            print(f'  {flag} ({where}): {reason}')
    missing = []
    for command in cells:
        for flag in sorted(declared[command].keys() - covered[command]):
            if flag in exclusions and command in exclusions[flag][1]:
                group, _, reason = exclusions[flag]
                if args.dry_run:
                    print(f'EXCLUDED {command} {flag} ({group}): {reason}')
                continue
            print(f'UNCOVERED {command} {flag}')
            missing.append((command, flag))
    if missing and not args.allow_uncovered:
        raise ValueError('uncovered replay or snapshot flags; review the list or use --allow-uncovered')
    return cells
