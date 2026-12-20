#!/usr/bin/env python3
"""Generate the density-candidate rows for 0 < L < 10**6.

The output is a witness, not proof that omitted keys are noncandidates.
"""
import itertools
import json
import math
from fractions import Fraction

BOUND = 10**6
DELTA = {2: 16, 3: 0, 5: 36, 7: 42, 11: 44, 13: 48}


def sieve(n):
    prime = bytearray(b'\x01') * (n + 1)
    prime[0] = prime[1] = 0
    for p in range(2, math.isqrt(n) + 1):
        if prime[p]:
            prime[p * p :: p] = bytes((n - p * p) // p + 1)
    return prime


def factor(n):
    out = []
    for p in range(2, math.isqrt(n) + 1):
        if p * p > n:
            break
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        if e:
            out.append((p, e))
    if n > 1:
        out.append((n, 1))
    return out


def score(period, factors, prime):
    ranges = [range(e + 1) for p, e in factors]
    layers = [[] for _ in factors]
    budget = 0
    for a in itertools.product(*ranges):
        m = math.prod(p ** j for (p, e), j in zip(factors, a))
        if m >= 4 and prime[m + 1]:
            budget += period // m
            i = max(i for i, j in enumerate(a) if j)
            layers[i].append((a[:i], Fraction(1, factors[i][0] ** a[i])))
    weights = []
    total = Fraction(0)
    den = 1
    for i, (p, e) in enumerate(factors):
        d = DELTA.get(p, 50)
        tails = [Fraction(1)] + [Fraction(100, (100 - d) * p ** j)
                                  for j in range(1, e + 1)] + [Fraction(0)]
        for t in itertools.product(*ranges[:i]):
            active = sum(w for a, w in layers[i] if all(x <= y for x, y in zip(a, t)))
            loss = max(0, active - Fraction(d, 100)) / Fraction(100 - d, 100)
            total += math.prod(weights[h][t[h]] for h in range(i)) * loss
        weights.append([a - b for a, b in zip(tails, tails[1:])])
        den *= (100 - d) * p ** e
    num = total * den
    assert num.denominator == 1
    return budget, num.numerator, den


def layer_witness(factors, prime):
    parts = []
    for i, (p, e) in enumerate(factors):
        terms = []
        for a in itertools.product(*(range(k + 1) for _, k in factors[:i])):
            m = math.prod(q ** j for (q, _), j in zip(factors[:i], a))
            for j in range(1, e + 1):
                d = m * p ** j
                if d >= 4 and prime[d + 1]:
                    terms.append(f'({list(a)}, {p ** (e-j)})')
        parts.append('[' + ', '.join(terms) + ']')
    return '[' + ', '.join(parts) + ']'


def main():
    prime = sieve(BOUND)
    budgets = [0] * BOUND
    for p in range(5, BOUND + 1, 2):
        if prime[p]:
            m = p - 1
            for k, period in enumerate(range(m, BOUND, m), 1):
                budgets[period] += k
    for period in range(1, BOUND):
        if budgets[period] < period:
            continue
        fs = factor(period)
        budget, num, den = score(period, fs, prime)
        assert budget == budgets[period] and num < den, period
        lean_factors = '[' + ', '.join(f'({p}, {e})' for p, e in fs) + ']'
        print(json.dumps(dict(period=period, budget=budget, factors=lean_factors,
                              layers=layer_witness(fs, prime),
                              numerator=num, denominator=den)))


if __name__ == '__main__':
    main()
