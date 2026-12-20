#!/usr/bin/env python3
"""Produce #273 proof inputs using the unchanged 10M packed/certified kernel pipeline."""
import argparse
from fractions import Fraction
import json
import math
from pathlib import Path

import gen_erdos273_scale as scale

BOUND = 22_000_000
SUFFIX = 'twenty_two_million'
TARGETS = (f'full_exclusion_{SUFFIX}', f'no_cover_below_{SUFFIX}',
           f'integer_cover_lcm_ge_{SUFFIX}')


def emit_headline(out, blocks):
    full, period, integer = TARGETS
    names = [scale.emit_join(out, blocks, i, min(i + 32, len(blocks)))
             for i in range(0, len(blocks), 32)]
    imports = ''.join(f'import Erdos273Scale.{name}\n' for name in names)
    proof = scale.join([f'Erdos273Scale.excluded{i:03}' for i in range(len(names))])
    (out/'Headline.lean').write_text(imports + f'''
namespace Erdos273
set_option maxRecDepth 12000

theorem {full} : ExcludesOn 1 {BOUND//2} :=
  {proof}

theorem {period} {{L : Nat}} (hL : 0 < L) (hb : L < {BOUND})
    (a : Nat → Nat) : ¬ CoversPeriod L a := excludes_of_even {full} hL hb a

theorem {integer} (classes : List ResidueClass)
    (he : ∀ c ∈ classes, eligible c.1) (hd : classes.Pairwise (fun c d => c.1 ≠ d.1))
    (hc : CoversIntegers classes) : {BOUND} ≤ coverLCM classes :=
  integer_bound_of_period_bound {period} classes he hd hc

#print axioms {full}
#print axioms {period}
#print axioms {integer}
end Erdos273
''')


def dense_indices(blocks):
    def divisor_weight(n):
        return math.prod(e + 1 for _, e in scale.factor(n))
    def top(fn):
        return set(sorted(range(len(blocks)), key=lambda i: (fn(blocks[i]), i))[-3:])
    return sorted({0, len(blocks) - 1} |
                  top(lambda b: len(b[3])) |
                  top(lambda b: len(b[4])) |
                  top(lambda b: sum(divisor_weight(2*m) for m in b[3])) |
                  top(lambda b: sum(divisor_weight(L) for L in b[4])))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('output', type=Path)
    p.add_argument('--sample', action='store_true')
    a = p.parse_args()
    scale.BOUND = BOUND
    prime, qs, blocks = scale.coverage_data(BOUND)
    sample = dense_indices(blocks)
    out = a.output/'Erdos273Scale'
    out.mkdir(parents=True, exist_ok=False)
    scale.emit_scale_data(out, qs)
    metadata = []
    for i, (lo, hi, slack, marks, keys) in enumerate(blocks):
        data = dict(lo=lo, hi=hi, slack=slack, marks=len(marks), keys=len(keys))
        if not a.sample or i in sample:
            rows = scale.emit_block(out, i, blocks[i], prime)
            best = max(rows, key=lambda r: Fraction(r['numerator'], r['denominator']), default=None)
            if best:
                data['max'] = str(Fraction(best['numerator'], best['denominator']))
                data['maxPeriod'] = best['period']
        metadata.append(data)
    if not a.sample:
        assert blocks[0][0] == 1 and blocks[-1][1] == BOUND//2
        assert all(a[1] == b[0] for a, b in zip(blocks, blocks[1:]))
        emit_headline(out, blocks)
    (a.output/'meta.json').write_text(json.dumps(dict(bound=BOUND, mode='sample' if a.sample else 'full',
                                                        blocks=metadata, sample=sample), indent=2) + '\n')
    print(f'{len(blocks)} blocks; {sum(len(b[3]) for b in blocks)} marks; '
          f'{sum(len(b[4]) for b in blocks)} keys; samples={sample}', flush=True)


if __name__ == '__main__':
    main()
