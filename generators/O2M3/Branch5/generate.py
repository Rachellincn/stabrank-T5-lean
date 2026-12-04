from collections import defaultdict
from itertools import combinations, product

import numpy as np

PRIME = 65537
PHASES = np.array([1, 256, 65536, 65281], dtype=np.int64)


def charts(n):
    for dim in range(n + 1):
        for pivots in combinations(range(n), dim):
            outside = [x for x in range(1 << n) if all(not (x >> p & 1) for p in pivots)]
            for base in outside:
                for tails in product(outside, repeat=dim):
                    directions = tuple(tail | (1 << p) for p, tail in zip(pivots, tails))
                    yield dim, pivots, base, directions


def atlas(n):
    words = set()
    for dim, pivots, base, directions in charts(n):
        indices = np.arange(1 << dim, dtype=np.int64)
        support = np.zeros(1 << dim, dtype=np.int64) + base
        for pos, direction in enumerate(directions):
            support ^= (indices >> pos & 1) * direction
        phases = np.zeros((4 ** dim, 1 << dim), dtype=np.int64)
        for pos in range(dim):
            phases += (np.arange(len(phases))[:, None] >> (2 * pos) & 3) * (indices >> pos & 1)
        pairs = [(i, j) for j in range(dim) for i in range(j)]
        for cross in range(1 << len(pairs)):
            exponent = phases.copy()
            for pos, (i, j) in enumerate(pairs):
                if cross >> pos & 1:
                    exponent += 2 * ((indices >> i) & (indices >> j) & 1)
            codes = [sum(int(digit) << (3 * int(x)) for digit, x in zip(row, support))
                     for row in (exponent % 4 + 1)]
            words.update(codes)
    codes = sorted(words)
    digits = np.array([[word >> (3 * x) & 7 for x in range(1 << n)] for word in codes])
    return codes, np.r_[0, PHASES][digits]


def branch(array, shift, mask, phase, n):
    pivot = ((shift or mask) & -(shift or mask)).bit_length() - 1
    xs = [x for x in range(1 << n) if not (x >> pivot & 1)]
    if not shift:
        xs = [x | (((1 - phase // 2) ^ ((x & mask).bit_count() & 1)) << pivot) for x in xs]
    signs = PHASES[[(phase + 2 * (x & mask).bit_count()) % 4 for x in xs]]
    return (array[..., xs] - array[..., [x ^ shift for x in xs]] * signs) % PRIME


def quotient(cols, rays):
    a, b = next(((a, b) for a, b in combinations(range(cols.shape[1]), 2)
                 if (cols[0, a] * cols[1, b] - cols[0, b] * cols[1, a]) % PRIME), (None, None))
    if a is None:
        return None, None
    u, v = cols
    delta = (u[a] * v[b] - u[b] * v[a]) % PRIME
    q = (delta * rays - rays[:, a, None] * ((v[b] * u - u[b] * v) % PRIME)
         - rays[:, b, None] * ((u[a] * v - v[a] * u) % PRIME)) % PRIME
    return (a, b), q


def rank(rows):
    rows = np.array(rows, dtype=np.int64).copy()
    r = 0
    for i in range(rows.shape[1]):
        cand = np.flatnonzero(rows[r:, i])
        if len(cand):
            other = r + cand[0]
            rows[[r, other]] = rows[[other, r]]
            rows[r] = rows[r] * pow(int(rows[r, i]), -1, PRIME) % PRIME
            rows[r+1:] = (rows[r+1:] - rows[r+1:, i, None] * rows[r]) % PRIME
            r += 1
    return r


def normalize(rows):
    leads = rows[np.arange(len(rows)), (rows != 0).argmax(axis=1)]
    inverses = np.array([pow(int(a), -1, PRIME) if a else 0 for a in leads])
    return rows * inverses[:, None] % PRIME


def find_cuts(cols, rays):
    cuts = []
    simple = 0
    exceptional = []
    for shift, mask in product(range(16), repeat=2):
        if shift == mask == 0:
            continue
        for phase in range((shift & mask).bit_count() % 2, 4, 2):
            reduced = branch(cols, shift, mask, phase, 4)
            pivots, quot = quotient(reduced, rays)
            if pivots is None:
                continue
            groups = defaultdict(list)
            for i, key in enumerate(map(tuple, normalize(quot))):
                groups[key].append(i)
            zeros = groups.pop((0,) * 8, [])
            if len(zeros) >= 2 and rank(rays[zeros]) >= 2:
                continue
            if any(len(group) + len(zeros) >= 3 and rank(rays[group + zeros]) >= 3
                   for group in groups.values()):
                continue
            cut = (shift, mask, phase, *pivots)
            cuts.append(cut)
            if not zeros and max(map(len, groups.values())) <= 2:
                simple += 1
            else:
                exceptional.append(cut)
    print(len(cuts), 'cuts,', simple, 'without zero images or triple fibers', flush=True)
    print('exceptional:', exceptional, flush=True)
    return cuts


def main():
    cols5 = np.array([[int(x.bit_count() % 2 == p) * int(PHASES[x.bit_count() // 2])
                       for x in range(32)] for p in range(2)], dtype=np.int64)
    cols = branch(cols5, 3, 28, 0, 5)
    codes3, rays3 = atlas(3)
    codes4, rays4 = atlas(4)
    print('atlas sizes', len(codes3), len(codes4), '\ncolumns', cols, flush=True)
    cuts = find_cuts(cols, rays3)
    coords = np.arange(16)
    fixed = np.array([np.all(rays4 == rays4[:, coords ^ shift] * PHASES[
        [(phase + 2 * (int(x) & mask).bit_count()) % 4 for x in coords]] % PRIME, axis=1)
        for shift, mask, phase, *_ in cuts])
    survivors = ~fixed.any(axis=0)
    print('survivors', survivors.sum(), 'rank', rank(rays4[survivors]), flush=True)
    not_covered = ~survivors
    greedy = []
    while not_covered.any():
        best = (fixed & not_covered).sum(axis=1).argmax()
        greedy.append(int(best))
        not_covered &= ~fixed[best]
    print('greedy', len(greedy), greedy, flush=True)
    _, q = quotient(cols, rays4[survivors])
    print('survivor quotient zero', np.count_nonzero(~q.any(axis=1)), flush=True)
    print('survivor span + cols', rank(np.vstack([cols, rays4[survivors]])), flush=True)
    print('codes', [c for c, keep in zip(codes4, survivors) if keep], flush=True)
    np.savez('/tmp/o2m3-branch5-data.npz', cuts=cuts, cols=cols, codes3=codes3, codes4=codes4,
             survivors=survivors, fixed=fixed, greedy=greedy)


if __name__ == '__main__':
    main()
