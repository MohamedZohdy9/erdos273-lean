#!/usr/bin/env python3
"""Sequential, hash-checked Lean 4.22.0 replay of the #273 22M exclusion (Linux)."""
import argparse
import fcntl
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time

from gen_erdos273_22m import TARGETS

KIT = Path(__file__).resolve().parents[1]
MANIFEST = KIT/'Erdos273/SCALE22M-SHA256SUMS.txt'
STANDARD = {'propext', 'Classical.choice', 'Quot.sound'}


def sha(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest() if hasattr(hashlib, 'file_digest') else hashlib.sha256(f.read()).hexdigest()


def inventory(root, paths):
    return {p.relative_to(root).as_posix(): sha(p) for p in sorted(paths)}


def state_save(path, state):
    tmp = path.with_suffix('.tmp')
    with tmp.open('w') as f:
        f.write(json.dumps(state, sort_keys=True) + '\n')
        f.flush()
        os.fsync(f.fileno())
    tmp.replace(path)
    fd = os.open(path.parent, os.O_RDONLY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)


def recorded(argv, cwd, log):
    t0 = time.monotonic()
    with log.open('w') as f:
        # subprocess launch with explicit CWD; wait4 reports Linux KiB for the process.
        proc = subprocess.Popen(argv, cwd=cwd, stdout=f, stderr=subprocess.STDOUT)
        _, status, usage = os.wait4(proc.pid, 0)
        rc = proc.returncode = os.waitstatus_to_exitcode(status)
    result = dict(wall=round(time.monotonic() - t0, 3), peakRSSKiB=usage.ru_maxrss,
                  user=round(usage.ru_utime, 3), sys=round(usage.ru_stime, 3))
    if rc:
        print(f'{log.stem} failed, exit {rc}: {result}', file=sys.stderr)
        print(log.read_text(errors='replace')[-16000:], file=sys.stderr)
        raise SystemExit(1)
    return result


def ordered(root, meta, sample):
    mod = root/'Erdos273Scale'
    yield from sorted(mod.glob('Strides*.lean'))
    yield mod/'Data.lean'
    ids = meta['sample'] if sample else range(len(meta['blocks']))
    for i in ids:
        yield mod/f'Scan{i:04}.lean'
        yield mod/f'Rows{i:04}.lean'
        if not sample and (i % 32 == 31 or i + 1 == len(ids)):
            yield mod/f'Join{i//32:03}.lean'
    if not sample:
        yield mod/'Headline.lean'


def check_axioms(audit):
    for name in TARGETS:
        needle = f"'Erdos273.{name}' depends on axioms: ["
        matching = [line for line in audit.splitlines() if line.startswith(needle)]
        if len(matching) != 1 or not matching[0].endswith(']') or set(matching[0][len(needle):-1].split(', ')) != STANDARD:
            raise RuntimeError(f'unexpected axiom audit for {name}: {matching}')


def run(a, root):
    start = time.monotonic()
    state_path = root/'state.json'
    logs = root/'log'
    artifact = root/'olean'
    lean, lake = shutil.which('lean'), shutil.which('lake')
    if not lean or not lake:
        raise SystemExit('Put Lean and Lake from Lean 4.22.0 on PATH')
    version = subprocess.check_output([lean, '--version'], text=True).strip()
    if not version.startswith('Lean (version 4.22.0,') or 'ba2cbbf09d49' not in version:
        raise SystemExit(f'Expected the Lean 4.22.0 release, found {version}')
    core = inventory(KIT, [KIT/name for name in ('lean-toolchain', 'lakefile.toml', 'lake-manifest.json',
                      'tools/rebuild-erdos273-22m.py', 'tools/gen_erdos273_22m.py',
                      'tools/gen_erdos273_scale.py', 'tools/gen_erdos273_data.py')]
                      + list((KIT/'Erdos273').rglob('*.lean')) + list((KIT/'CertKit').rglob('*.lean'))
                      + [KIT/'CertKit.lean', KIT/'Erdos273.lean'])
    if a.resume:
        state = json.loads(state_path.read_text())
        if (state['version'], state['core'], state['sample']) != (version, core, a.sample):
            raise SystemExit('Toolchain, mode or sources changed; use a fresh directory')
    else:
        if any(root.iterdir()):
            raise SystemExit('Use an empty scratch directory or --resume')
        logs.mkdir()
        argv = [sys.executable, str(KIT/'tools/gen_erdos273_22m.py'), str(root)]
        generation = recorded(argv + (['--sample'] if a.sample else []), KIT, logs/'Generate.log')
        print((logs/'Generate.log').read_text(), end='')
        state = dict(version=version, core=core, sample=a.sample, generation=generation,
                     proof=inventory(root, list((root/'Erdos273Scale').glob('*.lean')) + [root/'meta.json']), built=[])
        state_save(state_path, state)
    meta = json.loads((root/'meta.json').read_text())
    sources = list(ordered(root, meta, a.sample))
    if inventory(root, sources + [root/'meta.json']) != state['proof']:
        raise SystemExit('Generated source inventory differs from the checkpoint')
    if a.prepare_only:
        print(f'Ready: {len(sources)} modules; generation {state["generation"]}', flush=True)
        return
    if not a.sample:
        expected = {}
        for line in MANIFEST.read_text().splitlines():
            digest, name = line.split('  ', 1)
            if name in expected:
                raise SystemExit('Duplicate path in release manifest')
            expected[name] = digest
        if expected != state['proof']:
            raise SystemExit('Generated sources differ from the release manifest')
    done = state['built']
    if len(done) > len(sources):
        raise SystemExit('Invalid checkpoint length')
    for source, row in zip(sources, done):
        obj = artifact/source.relative_to(root).with_suffix('.olean')
        if source.stem != row['module'] or not obj.is_file() or sha(obj) != row['oleanSha256']:
            raise SystemExit(f'Checkpoint artifact changed or missing: {obj.name}')
    (artifact/'Erdos273Scale').mkdir(parents=True, exist_ok=True)
    shared = recorded([lake, 'build', '+Erdos273.Scaled'], KIT, logs/'Core-current.log')
    if 'coreBuild' not in state:
        state['coreBuild'] = shared
        state_save(state_path, state)
    os.environ['LEAN_PATH'] = os.pathsep.join(map(str, [artifact, KIT/'.lake/build/lib/lean']))
    if a.rss_limit_kib is not None and max(row['peakRSSKiB'] for row in [state['generation'], state['coreBuild'], *done]) > a.rss_limit_kib:
        raise SystemExit('Existing measured RSS is above the requested stop gate')
    for source in sources[len(done):]:
        obj = artifact/source.relative_to(root).with_suffix('.olean')
        row = recorded([lean, '--root='+str(root), '-o', str(obj), str(source)], root, logs/(source.stem+'.log'))
        with obj.open('rb') as f:
            os.fsync(f.fileno())
        done.append(dict(module=source.stem, **row, oleanBytes=obj.stat().st_size, oleanSha256=sha(obj)))
        state_save(state_path, state)
        if a.rss_limit_kib is not None and row['peakRSSKiB'] > a.rss_limit_kib:
            raise SystemExit(f'Stopped at RSS gate: {source.stem} used {row["peakRSSKiB"]} KiB')
        if time.monotonic() - start >= a.budget_seconds and len(done) < len(sources):
            print(f'Checkpoint {len(done)}/{len(sources)}: {source.stem}', flush=True)
            return
    if not a.sample:
        audit = (logs/'Headline.log').read_text()
        check_axioms(audit)
        print(audit, end='')
    print(f'Completed {len(done)} modules; sum of module seconds {sum(r["wall"] for r in done):.3f}; '
          f'maximum process RSS {max(r["peakRSSKiB"] for r in done)} KiB; '
          f'Lean objects {sum(r["oleanBytes"] for r in done)} bytes', flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('directory', type=Path)
    p.add_argument('--resume', action='store_true')
    p.add_argument('--sample', action='store_true', help='check the dense benchmark instead of the full theorem')
    p.add_argument('--prepare-only', action='store_true', help='generate witnesses without any Lean build')
    p.add_argument('--budget-seconds', type=float, default=float('inf'), help='stop at a module boundary after this time')
    p.add_argument('--rss-limit-kib', type=int, help='checkpoint and stop after a process exceeds this Linux peak RSS')
    a = p.parse_args()
    root = a.directory.resolve()
    root.mkdir(parents=True, exist_ok=True)
    with root.with_name(root.name+'.lock').open('a') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        run(a, root)


if __name__ == '__main__':
    main()
