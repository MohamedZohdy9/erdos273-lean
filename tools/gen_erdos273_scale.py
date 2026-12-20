#!/usr/bin/env python3
"""Untrusted producers for a 10M replay; proof checks all exclusions in Lean."""
import argparse
import itertools
import json
import math
from fractions import Fraction
from pathlib import Path

import numpy as np

from gen_erdos273_data import DELTA, factor

BOUND = 10_000_000
CAP = 4094
SCALE = 1 << 20
BLOCK = 4096


def ceildiv(x, y):
    return (x + y - 1) // y


def list_nat(xs):
    return '[' + ', '.join(map(str, xs)) + ']'


def factor_src(n):
    return '[' + ', '.join(f'({p}, {e})' for p, e in factor(n)) + ']'


def zeta_score(period, prime):
    """Same integer formula as Lean, with in-place prefix sums on the grid."""
    fs = factor(period)
    ranges = [range(e + 1) for _, e in fs]
    powers = [[p**j for j in r] for (p, _), r in zip(fs, ranges)]
    layers = []
    numerator, denominator = 0, 1
    masses = []
    budget = 0
    for i, (p, e) in enumerate(fs):
        d = DELTA.get(p, 50)
        b = p**e
        grids = list(itertools.product(*ranges[:i]))
        entries = dict.fromkeys(grids, 0)
        terms = []
        for a in grids:
            m = math.prod(powers[j][t] for j, t in enumerate(a))
            for k in range(1, e + 1):
                modulus = m * powers[i][k]
                if modulus >= 4 and prime(modulus + 1):
                    budget += period // modulus
                    v = powers[i][e-k]
                    terms.append(f'({list_nat(a)}, {v})')
                    entries[a] += v
        for j in range(i):
            for a in grids:
                if a[j] != 0:
                    entries[a] += entries[a[:j] + (a[j]-1,) + a[j+1:]]
        layer = sum(math.prod(masses[j][t] for j, t in enumerate(a)) *
                    max(0, 100*v-d*b) for a, v in entries.items())
        tails = [(100-d)*b] + [100 * powers[i][e-k] for k in range(1, e+1)] + [0]
        masses.append([x-y for x, y in itertools.pairwise(tails)])
        numerator = numerator * tails[0] + layer
        denominator *= tails[0]
        layers.append('[' + ', '.join(terms) + ']')
    return dict(period=period, budget=budget, factors=factor_src(period),
                layers='[' + ', '.join(layers) + ']', numerator=numerator, denominator=denominator)


def sieve_prime(n):
    a = np.ones(n+1, dtype=np.bool_)
    a[:2] = False
    for p in range(2, math.isqrt(n)+1):
        if a[p]:
            a[p*p::p] = False
    return a


def coverage_data(bound):
    end = (bound+1)//2
    prime = sieve_prime(bound)
    qs = [q for q in range(2, CAP+1) if prime[2*q+1]]
    weight = np.zeros(end, dtype=np.uint32)
    for q in qs:
        weight[q::q] += ceildiv(SCALE, q)
    budget = np.zeros(end, dtype=np.uint32)
    for q0 in np.flatnonzero(prime[5::2]):
        q = int(q0) + 2
        budget[q::q] += np.arange(1, (end-1)//q+1, dtype=np.uint32)
    starts = list(range(1, end, BLOCK))
    blocks = []
    for lo in starts:
        hi = min(lo + BLOCK, end)
        slack = ceildiv(SCALE*((hi-1)//(CAP+1)+1), 2*(CAP+1))
        marks = (np.flatnonzero(weight[lo:hi] >= 2*SCALE-slack) + lo).tolist()
        keys = ((np.flatnonzero(budget[lo:hi] >= 2*np.arange(lo, hi, dtype=np.uint32))+lo)*2).tolist()
        assert set(keys).issubset({2*m for m in marks})
        blocks.append((lo, hi, slack, marks, keys))
    return prime, qs, blocks


SETTINGS = 'set_option maxHeartbeats 0\nset_option maxRecDepth 30000\n'


def scan_src(lo, hi, slack, marks, qs=None, baseline=False):
    if baseline:
        imports = 'import Erdos273.Candidate.Table.Data\nimport Erdos273.Candidate.FastPacked\n'
        qs_src = ''
        check = (f'checkBlock qs marks {lo} {hi-lo}' if qs is None else
                 f'fastCheckBlock cutoff qs marks {lo} {hi-lo}')
    else:
        imports = 'import Erdos273.Candidate.FastPacked\n'
        qs_src = f'private def qs : List Nat := {list_nat(qs)}\n'
        check = f'fastCheckBlock (2*scale-{slack}) qs marks {lo} {hi-lo}'
    return (imports + '\nnamespace Erdos273.Candidate\n' + SETTINGS + qs_src +
            f'private def marks : List Nat := {list_nat(marks)}\n'
            f'theorem benchScan : {check} = true := by decide +kernel\n'
            '#print axioms benchScan\nend Erdos273.Candidate\n')


def exact_src(marks, keys):
    st = set(keys)
    marks_src = '[' + ', '.join(f'({m}, {"[]" if 2*m in st else factor_src(2*m)})' for m in marks) + ']'
    return ('import Erdos273.Candidate.Quick\n\nnamespace Erdos273.Candidate\n' + SETTINGS +
            f'private def xs : List Mark := {marks_src}\nprivate def ks : List Nat := {list_nat(keys)}\n'
            'theorem benchExact : xs.all (quickMarkOk ks) = true := by decide +kernel\n'
            '#print axioms benchExact\nend Erdos273.Candidate\n')


def row_src(rows, bound):
    parts = ['import Erdos273.Headline\n\nnamespace Erdos273\n' + SETTINGS]
    for i, row in enumerate(rows):
        parts.append(f'private def r{i} : Row := ⟨{{period}}, {{budget}}, {{factors}}, {{layers}}, {{numerator}}, {{denominator}}⟩\n'.format(**row))
        parts.append(f'theorem benchRow{i} : r{i}.ValidAt {bound} := by decide +kernel\n')
        parts.append(f'#print axioms benchRow{i}\n')
    parts.append('end Erdos273\n')
    return ''.join(parts)



def divisor_list(fs):
    for a in itertools.product(*(range(e+1) for _, e in fs)):
        yield math.prod(p**j for (p, _), j in zip(fs, a))


def composite_reject(period, prime, composite_factor):
    xs = [(m, composite_factor(m+1)) for m in sorted(divisor_list(factor(period)))
          if m >= 4 and m % 2 == 0 and not prime(m+1)]
    assert all(2 <= d < m+1 and (m+1)%d == 0 for m,d in xs)
    def emit(items):
        if not items:
            return '0'
        if len(items) == 1:
            return str(items[0][1])
        mid = len(items)//2
        return f'(if m < {items[mid][0]} then {emit(items[:mid])} else {emit(items[mid:])})'
    return f'(fun m => {emit(xs)})' if len(xs) > 1 else f'(fun _ => {emit(xs)})'


def small_factor(n):
    for p in range(3, math.isqrt(n)+1, 2):
        if n%p == 0:
            return p
    raise ValueError(f'{n} is prime or not an odd composite')


def scaled_rows_src(rows, bound, prime, composite_factor):
    parts = ['import Erdos273.Scaled\n\nnamespace Erdos273\n' + SETTINGS]
    for i, row in enumerate(rows):
        reject = composite_reject(row['period'], prime, composite_factor)
        parts.append(f'private def r{i} : CertifiedRow := ⟨{{period}}, {{factors}}, {reject}, {{numerator}}, {{denominator}}⟩\n'.format(**row))
        parts.append(f'theorem benchRow{i} : r{i}.Valid {bound} := by decide +kernel\n')
        parts.append(f'#print axioms benchRow{i}\n')
    parts.append('end Erdos273\n')
    return ''.join(parts)


def scaled_exact_src(marks, keys, prime, composite_factor):
    st = set(keys)
    marks_src = '[' + ', '.join(f'⟨{m}, ' + ('[], (fun _ => 0)' if 2*m in st else
              f'{factor_src(2*m)}, {composite_reject(2*m, prime, composite_factor)}') + '⟩' for m in marks) + ']'
    return ('import Erdos273.Scaled\n\nnamespace Erdos273.Candidate\n' + SETTINGS +
            f'private def xs : List CertifiedMark := {marks_src}\nprivate def ks : List Nat := {list_nat(keys)}\n'
            'theorem benchExact : xs.all (certifiedMarkOk ks) = true := by decide +kernel\n'
            '#print axioms benchExact\nend Erdos273.Candidate\n')



def emit_scale_data(root, qs):
    chunks = []
    for i, lo in enumerate(range(0, CAP+1, 128)):
        length = min(128, CAP+1-lo)
        name = f'Strides{i:02}'
        chunks.append(name)
        (root / (name + '.lean')).write_text(
            'import Erdos273.Scaled\n\nnamespace Erdos273Scale\nopen Erdos273.Candidate\n'
            + SETTINGS + f'def q{i:02} : List Nat := {list_nat(q for q in qs if lo <= q < lo+length)}\n'
            f'theorem qok{i:02} : q{i:02} = smallQsRange {lo} {length} := by decide +kernel\n'
            'end Erdos273Scale\n')
    def pair_join(names, fn):
        if len(names) == 1:
            return names[0]
        mid = len(names)//2
        return fn(pair_join(names[:mid], fn), pair_join(names[mid:], fn))
    ids = range(len(chunks))
    qnames = pair_join([f'q{i:02}' for i in ids], lambda a, b: f'({a} ++ {b})')
    proof = pair_join([f'qok{i:02}' for i in ids], lambda a, b: f'(smallQsRange_join {a} {b})')
    (root / 'Data.lean').write_text(''.join(f'import Erdos273Scale.{name}\n' for name in chunks)
            + '\nnamespace Erdos273Scale\nopen Erdos273 Erdos273.Candidate\n'
            + SETTINGS + f'def qs : List Nat := {qnames}\n'
            f'theorem qs_ok : qs = smallQsAt {CAP} := {proof}.trans (smallQsRange_zero {CAP})\n'
            f'theorem cap_ok : scale*({CAP}+1) < radix := by decide\nend Erdos273Scale\n')


def emit_block(root, index, block, prime):
    lo, hi, slack, marks, keys = block
    pick = lambda n: prime[n]
    rows = [zeta_score(period, pick) for period in keys]
    assert all(r['budget'] >= r['period'] and r['numerator'] < r['denominator'] for r in rows)
    st = set(keys)
    marks_src = '[' + ', '.join(f'⟨{m}, ' + ('[], (fun _ => 0)' if 2*m in st else
              f'{factor_src(2*m)}, {composite_reject(2*m, pick, small_factor)}') + '⟩' for m in marks) + ']'
    check = (f'import Erdos273Scale.Data\n\nnamespace Erdos273Scale.B{index:04}\nopen Erdos273 Erdos273.Candidate\n'
             + SETTINGS + f'def xs : List CertifiedMark := {marks_src}\n'
             f'def keys : List Nat := {list_nat(keys)}\n'
             f'theorem marked_shape : ascending (xs.map CertifiedMark.half) = true ∧ '
             f'xs.all (fun x => decide ({lo} ≤ x.half ∧ x.half < {hi})) = true := by decide +kernel\n'
             f'theorem key_shape : ascending keys = true ∧ keys.all '
             f'(fun l => decide ({2*lo} ≤ l ∧ l < {2*hi})) = true := by decide +kernel\n'
             f'private theorem scan : fastCheckBlock (2*scale-{slack}) qs (xs.map CertifiedMark.half) '
             f'{lo} {hi-lo} = true := by decide +kernel\n'
             'private theorem exacts : xs.all (certifiedMarkOk keys) = true := by decide +kernel\n'
             f'theorem covered : CompleteOn keys {lo} {hi} :=\n'
             f'  certifiedBlock_sound {CAP} {slack} qs keys qs_ok cap_ok {lo} {hi-lo} xs (by decide) scan exacts\n'
             f'end Erdos273Scale.B{index:04}\n')
    (root / f'Scan{index:04}.lean').write_text(check)
    body = [f'import Erdos273Scale.Scan{index:04}\n\nnamespace Erdos273Scale.B{index:04}\nopen Erdos273\n', SETTINGS]
    for i, row in enumerate(rows):
        reject = composite_reject(row['period'], pick, small_factor)
        body.append(f'private def r{i} : CertifiedRow := ⟨{{period}}, {{factors}}, {reject}, {{numerator}}, {{denominator}}⟩\n'.format(**row))
        body.append(f'private theorem h{i} : r{i}.Valid {BOUND} := by decide +kernel\n')
    body.append('private def rows : List CertifiedRow := [' + ', '.join(f'r{i}' for i in range(len(rows))) + ']\n')
    body.append(f'private theorem validRows : ∀ r ∈ rows, r.Valid {BOUND} := by\n')
    if not rows:
        body.append('  simp [rows]\n')
    elif len(rows) == 1:
        body.append('  intro r h\n  have he : r = r0 := by simpa [rows] using h\n  subst r\n  exact h0\n')
    else:
        body.append('  intro r h\n  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at h\n'
                    '  rcases h with ' + ' | '.join('rfl' for _ in rows) + '\n' +
                    ''.join(f'  · exact h{i}\n' for i in range(len(rows))))
    body.append(f'theorem excluded : ExcludesOn {lo} {hi} := by\n'
                f'  apply excludesOn_of_rows {BOUND} {lo} {hi} rows validRows\n'
                '  have he : rows.map CertifiedRow.period = keys := by rfl\n'
                '  rw [he]\n  exact covered\n'
                f'end Erdos273Scale.B{index:04}\n')
    (root / f'Rows{index:04}.lean').write_text(''.join(body))
    return rows


def join(names):
    if len(names) == 1:
        return names[0]
    mid = len(names)//2
    return f'(excludesOn_join {join(names[:mid])} {join(names[mid:])})'


def emit_join(root, blocks, start, stop):
    i = start//32
    names = range(start, stop)
    src = ''.join(f'import Erdos273Scale.Rows{j:04}\n' for j in names)
    src += ('\nnamespace Erdos273Scale\nopen Erdos273\n'
            f'theorem excluded{i:03} : ExcludesOn {blocks[start][0]} {blocks[stop-1][1]} :=\n  ' +
            join([f'B{j:04}.excluded' for j in names]) + '\nend Erdos273Scale\n')
    name = f'Join{i:03}'
    (root / f'{name}.lean').write_text(src)
    return name


def emit_full(root, blocks):
    names = [emit_join(root, blocks, i, min(i+32, len(blocks))) for i in range(0, len(blocks), 32)]
    src = ''.join(f'import Erdos273Scale.{name}\n' for name in names)
    src += ('\nnamespace Erdos273\nset_option maxRecDepth 12000\n'
            'theorem full_exclusion_ten_million : ExcludesOn 1 5000000 :=\n  ' +
            join([f'Erdos273Scale.excluded{i:03}' for i in range(len(names))]) + '\n\n'
            'theorem no_cover_below_ten_million {L : Nat} (hL : 0 < L) (hb : L < 10000000)\n'
            '    (a : Nat → Nat) : ¬ CoversPeriod L a := excludes_of_even full_exclusion_ten_million hL hb a\n\n'
            'theorem integer_cover_lcm_ge_ten_million (classes : List ResidueClass)\n'
            '    (he : ∀ c ∈ classes, eligible c.1) (hd : classes.Pairwise (fun c d => c.1 ≠ d.1))\n'
            '    (hc : CoversIntegers classes) : 10000000 ≤ coverLCM classes :=\n'
            '  integer_bound_of_period_bound no_cover_below_ten_million classes he hd hc\n\n'
            '#print axioms full_exclusion_ten_million\n#print axioms no_cover_below_ten_million\n'
            '#print axioms integer_cover_lcm_ge_ten_million\nend Erdos273\n')
    (root / 'Headline.lean').write_text(src)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('output', type=Path)
    ap.add_argument('--all', action='store_true', help='generate the complete build inputs')
    ap.add_argument('--linked', action='store_true', help='generate linked proof modules for samples')
    a = ap.parse_args()
    a.output.mkdir(parents=True, exist_ok=True)
    prime, qs, blocks = coverage_data(BOUND)
    samples = {0, len(blocks)-1}
    for start in range(0, len(blocks), 123):
        indices = list(range(start, min(start+123, len(blocks))))
        ranked = sorted(indices, key=lambda i: len(blocks[i][3]))
        for x in (0.25, 0.5, 0.75, 1):
            samples.add(ranked[int((len(ranked)-1)*x)])
        samples.add(max(indices, key=lambda i: len(blocks[i][4])))
    if a.all or a.linked:
        imports = a.output / 'Erdos273Scale'
        imports.mkdir(exist_ok=True)
        emit_scale_data(imports, qs)
    metadata = []
    for i, (lo, hi, slack, marks, keys) in enumerate(blocks):
        metadata.append(dict(lo=lo, hi=hi, slack=slack, marks=len(marks), keys=len(keys)))
        if a.all or (a.linked and i in samples):
            linked_rows = emit_block(imports, i, blocks[i], prime)
            metadata[-1]['max'] = str(max((Fraction(r['numerator'], r['denominator']) for r in linked_rows), default=0))
        if not a.all and i in samples:
            prefix = a.output / f'B{i:04}'
            prefix.with_suffix('.Scan.lean').write_text(scan_src(lo, hi, slack, marks, qs))
            prefix.with_suffix('.Exact.lean').write_text(exact_src(marks, keys))
            rows = [zeta_score(period, lambda n: prime[n]) for period in keys]
            assert all(r['budget'] >= r['period'] and r['numerator'] < r['denominator'] for r in rows)
            prefix.with_suffix('.CertExact.lean').write_text(scaled_exact_src(marks, keys, lambda n: prime[n], small_factor))
            metadata[-1]['sampleMax'] = str(max((Fraction(r['numerator'], r['denominator']) for r in rows), default=0))
            if rows:
                prefix.with_suffix('.Rows.lean').write_text(row_src(rows, BOUND))
                prefix.with_suffix('.CertRows.lean').write_text(scaled_rows_src(rows, BOUND, lambda n: prime[n], small_factor))
    if a.all:
        emit_full(imports, blocks)
    # Same marks, stride list, cutoff and interval for a direct A/B test.
    for i in (() if a.all else (0, 35, 80, 121)):
        lo = 1+i*BLOCK
        hi = min(lo+BLOCK, 500_000)
        qold = [q for q in qs if q <= 1024]
        w = np.zeros(hi-lo, dtype=np.uint32)
        for q in qold:
            w[-lo%q::q] += ceildiv(SCALE, q)
        marks = (np.flatnonzero(w >= 2*SCALE-249_613) + lo).tolist()
        for variant, qopt in [('Old', None), ('Fast', qold)]:
            (a.output / f'AB{i:03}{variant}.lean').write_text(scan_src(lo, hi, 249_613, marks, qopt, baseline=True))
    (a.output / 'meta.json').write_text(json.dumps(dict(blocks=metadata, samples=sorted(samples)), indent=2))
    print(f'{len(blocks)} blocks, {sum(len(b[3]) for b in blocks)} marks, {sum(len(b[4]) for b in blocks)} exact keys, {len(samples)} sampled blocks')


if __name__ == '__main__':
    main()
