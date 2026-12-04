"""Enumerate the second measurements and find a small set covering the four-qubit atlas."""
from argparse import ArgumentParser
from itertools import combinations, product
import numpy as np

P = 65537
PHASE = np.array([1, 256, P - 1, P - 256], dtype=np.int64)


def charts(n, pivot_mask):
    pivots = [j for j in range(n) if pivot_mask >> j & 1]
    tails = [x for x in range(1 << n) if x & pivot_mask == 0]
    for base in tails:
        for dirs in product(tails, repeat=len(pivots)):
            points = [base]
            for tail, pivot in zip(dirs, pivots):
                direction = tail | 1 << pivot
                points += [x ^ direction for x in points]
            yield points


def exponents(dim, linear, cross):
    for t in range(1 << dim):
        diagonal = sum(linear >> (2 * j) & 3 for j in range(dim) if t >> j & 1)
        off_diagonal = sum(cross >> (k * (k - 1) // 2 + j) & 1
                           for k in range(dim) for j in range(k)
                           if t >> j & 1 and t >> k & 1)
        yield (diagonal + 2 * off_diagonal) % 4


def atlas(n):
    for pivot_mask in range(1 << n):
        dim = pivot_mask.bit_count()
        for points in charts(n, pivot_mask):
            for linear in range(4**dim):
                for cross in range(2 ** (dim * (dim - 1) // 2)):
                    values = [0] * (1 << n)
                    for x, phase in zip(points, exponents(dim, linear, cross)):
                        values[x] = int(PHASE[phase])
                    yield values


def images(values, shift, mask, phase):
    points = list(range(values.shape[-1]))
    source = [x ^ shift for x in points]
    diagonal = [(int(PHASE[phase]) * (-1) ** ((mask & x).bit_count() % 2)) % P for x in points]
    return values[..., source] * diagonal % P


def cuts():
    for shift, mask, phase in product(range(16), range(16), range(4)):
        if phase % 2 != (shift & mask).bit_count() % 2 or not (shift or mask):
            continue
        pivot_bit = (shift or mask) & -(shift or mask)
        pivot = pivot_bit.bit_length() - 1
        def section(x):
            y = ((x // pivot_bit) * 2 * pivot_bit) + (x % pivot_bit)
            if not shift and ((mask & y).bit_count() + phase // 2) % 2 == 0:
                y |= pivot_bit
            return y
        yield shift, mask, phase, pivot, [section(x) for x in range(8)]


def good(columns, rays):
    for i, j in combinations(range(8), 2):
        a, b = columns[:, i]
        c, d = columns[:, j]
        det = (a*d-b*c) % P
        if det:
            break
    else:
        return None
    q = (det * rays - rays[:, i, None] * ((d*columns[0] - c*columns[1]) % P)
         - rays[:, j, None] * ((a*columns[1] - b*columns[0]) % P)) % P
    nz = q != 0
    if not nz.any(axis=1).all():
        return None
    lead = q[np.arange(len(q)), nz.argmax(axis=1)]
    # Python computes the inverse in the prime field exactly.
    inverse = np.array([pow(int(k), -1, P) for k in lead], dtype=np.int64)
    norms = q * inverse[:, None] % P
    order = np.lexsort(norms.T)
    same = (norms[order][1:] == norms[order][:-1]).all(axis=1)
    ts = np.flatnonzero(same[:-1] & same[1:])
    for t in ts:
        start = t
        while start > 0 and same[start - 1]:
            start -= 1
        u, v, w = rays[order[[start, start+1, t+2]]]
        k = np.flatnonzero(u)[0]
        v = (v - v[k] * u) % P
        w = (w - w[k] * u) % P
        l = np.flatnonzero(v)[0]
        if ((v[l] * w - w[l] * v) % P).any():
            return None
    return i, j


def select_cuts():
    rays3 = np.array(list(atlas(3)), dtype=np.int64)
    leads = rays3[np.arange(len(rays3)), (rays3 != 0).argmax(axis=1)]
    scale = np.array([pow(int(lead), -1, P) for lead in leads], dtype=np.int64)
    rays3 = np.unique(rays3 * scale[:, None] % P, axis=0)
    rays4 = np.unique(np.array(list(atlas(4)), dtype=np.int64), axis=0)
    parity = np.array([[int(PHASE[x.bit_count() // 2]) if x.bit_count() % 2 == b else 0
                        for x in range(32)] for b in range(2)], dtype=np.int64)
    cols = (parity - images(parity, 3, 4, 0))[:, ::2] % P
    good_cuts = []
    for shift, mask, phase, pivot, section in cuts():
        subcols = (cols - images(cols, shift, mask, phase))[:, section] % P
        rows = good(subcols, rays3)
        if rows is not None:
            fixed = np.all(images(rays4, shift, mask, phase) == rays4, axis=1)
            good_cuts.append(((shift, mask, phase, pivot, section, *rows), fixed))
    uncovered = np.ones(len(rays4), dtype=bool)
    remaining = good_cuts[:]
    selected = []
    while uncovered.any():
        weights = [np.count_nonzero(uncovered & fixed) for _, fixed in remaining]
        idx = max(range(len(weights)), key=weights.__getitem__)
        if weights[idx] == 0:
            raise ValueError(f'{uncovered.sum()} chart representatives remain uncovered')
        cut, fixed = remaining.pop(idx)
        uncovered &= ~fixed
        selected.append(cut)
    fixed_by = {cut[:3]: fixed for cut, fixed in good_cuts}
    counts = sum(fixed_by[cut[:3]].astype(np.int16) for cut in selected)
    retained = []
    for cut in reversed(selected):
        fixed = fixed_by[cut[:3]]
        if np.all(counts[fixed] >= 2):
            counts[fixed] -= 1
        else:
            retained.append(cut)
    return cols, good_cuts, rays4, list(reversed(retained))


def emit_data(cols, selected):
    print("private def raySamples3 : List (List F) := [")
    for ray in atlas(3):
        print(f"  {ray},")
    print("]\n")

    print("private def measurements : Array Measurement := #[")
    for shift, mask, phase, pivot, _, row0, row1 in selected:
        tail = 0 if shift else (mask & ((1 << pivot) - 1)) | ((mask >> (pivot + 1)) << pivot)
        offset = 0 if shift else 1 - phase // 2
        print(f"  ⟨{shift}, {mask}, {phase}, {pivot}, {tail}, {offset}, {row0}, {row1}⟩,")
    print("]\n")
    for b in range(2):
        print(f"private def col{b} : List F := {cols[b].tolist()}")

    for pivot_mask in range(16):
        dim = pivot_mask.bit_count()
        print(f"\nprivate def charts{pivot_mask} : List (List ℕ × Array ℕ) := [")
        for points in charts(4, pivot_mask):
            coords = [points.index(x) if x in points else 16 for x in range(16)]
            compatible = [(j, shift, mask, phase)
                          for j, (shift, mask, phase, *_) in enumerate(selected)
                          if all((x ^ shift) in points for x in points)]
            rows = []
            for linear in range(4**dim):
                word = 0
                for cross in range(2 ** (dim * (dim - 1) // 2)):
                    values = dict(zip(points, exponents(dim, linear, cross)))
                    j = next(j for j, shift, mask, phase in compatible if all(
                        (values[x ^ shift] + phase + 2 * (x & mask).bit_count() - values[x]) % 4 == 0
                        for x in points))
                    word |= j << (7 * cross)
                rows.append(word)
            print(f"  ({coords}, #[{', '.join(map(str, rows))}]),")
        print("]")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--lean-data", action="store_true", help="print the data definitions")
    args = parser.parse_args()
    cols, good_cuts, rays4, selected = select_cuts()
    if args.lean_data:
        emit_data(cols, selected)
    else:
        print(f"{len(good_cuts)} admissible cuts, {len(selected)} selected")
        print(f"All {len(rays4)} distinct chart representatives are fixed by a selected cut.")


if __name__ == "__main__":
    main()
