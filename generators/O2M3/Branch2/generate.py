from itertools import combinations, product
import argparse

import numpy as np

PRIME = 65537
ROOTS = np.array([1, 256, 65536, 65281, 0], dtype=np.int64)

def charts(n):
    for dim in range(n + 1):
        for pivots in combinations(range(n), dim):
            others = tuple(j for j in range(n) if j not in pivots)
            free_words = tuple(sum(bit << j for bit, j in zip(bits, others))
                               for bits in product(range(2), repeat=len(others)))
            for base in free_words:
                for free_dirs in product(free_words, repeat=dim):
                    dirs = tuple((1 << j) | free for j, free in zip(pivots, free_dirs))
                    points = tuple(base ^ xor_words(dirs, t) for t in range(2**dim))
                    yield pivots, base, dirs, points

def xor_words(dirs, t):
    word = 0
    for i, dr in enumerate(dirs):
        if t >> i & 1:
            word ^= dr
    return word

def atlas(n):
    blocks = []
    for pivots, base, dirs, points in charts(n):
        dim = len(pivots)
        pairs = tuple((i, j) for j in range(dim) for i in range(j))
        block = np.full((4**dim * 2**len(pairs), 2**n), 4, dtype=np.int64)
        for linear in range(4**dim):
            for cross in range(2**len(pairs)):
                for t, word in enumerate(points):
                    phase = sum((linear >> (2*i)) & 3 for i in range(dim) if t >> i & 1)
                    phase += 2*sum((cross >> k) & 1 for k, (i,j) in enumerate(pairs)
                                   if t >> i & 1 and t >> j & 1)
                    block[(linear << len(pairs)) | cross, word] = phase % 4
        blocks.append(block)
    return np.concatenate(blocks)

def columns():
    return np.array([[sum(int(ROOTS[y.bit_count()//2]) for y in (2*x, 2*x ^ 3)
                          if y.bit_count() % 2 == b) % PRIME
                      for b in range(2)] for x in range(16)])

def signed_paulis():
    for shift in range(16):
        for mask in range(16):
            if shift == mask == 0:
                continue
            for phase in range((shift & mask).bit_count() % 2, 4, 2):
                yield shift, mask, phase

def action(shift, mask, phase):
    return np.array([ROOTS[(phase + 2*(x & mask).bit_count()) % 4] for x in range(16)])

def slice_words(shift, mask, phase):
    pivot = ((shift or mask) & -(shift or mask)).bit_length()-1
    for x in range(8):
        y = ((x >> pivot) << (pivot+1)) | (x & ((1 << pivot)-1))
        if not shift:
            y |= ((1 + phase//2 + (y & mask).bit_count()) % 2) << pivot
        yield y

def quotient(cols, rays, a, b):
    delta = (int(cols[a,0])*int(cols[b,1]) - int(cols[b,0])*int(cols[a,1])) % PRIME
    if delta == 0:
        return None
    first = (cols[b,1]*cols[:,0] - cols[b,0]*cols[:,1]) % PRIME
    second = (cols[a,0]*cols[:,1] - cols[a,1]*cols[:,0]) % PRIME
    return (delta*rays - rays[:,[a]]*first - rays[:,[b]]*second) % PRIME

def normalized(rays):
    heads = rays[np.arange(len(rays)), np.argmax(rays != 0, axis=1)]
    if not np.all(heads):
        return None
    inverses = np.array([pow(int(head), -1, PRIME) for head in heads], dtype=np.int64)
    return rays * inverses[:,None] % PRIME

def rank(rows):
    rows = np.array(rows).copy()
    rank_so_far = 0
    for j in range(rows.shape[1]):
        inds = np.flatnonzero(rows[rank_so_far:, j])
        if len(inds) == 0:
            continue
        k = rank_so_far + inds[0]
        rows[[k,rank_so_far]] = rows[[rank_so_far,k]]
        u = rows[rank_so_far]
        rows[rank_so_far+1:] = (rows[rank_so_far+1:] -
            (rows[rank_so_far+1:,j] * pow(int(u[j]), -1, PRIME) % PRIME)[:,None] * u) % PRIME
        rank_so_far += 1
    return rank_so_far

LABEL_BASIS = (144, 236, 91, 247, 79)
LABEL_SPACE = sorted({xor_words(LABEL_BASIS, t) for t in range(32)})
DIGITS = {0: 0, 1: 1, 256: 2, 65536: 3, 65281: 4}
FORM_ROOTS = (0, 1, 256, 65536, 65281)


def small_columns(cols, shift, mask, phase):
    words = list(slice_words(shift, mask, phase))
    return (cols[words] -
            action(shift, mask, phase)[words, None] * cols[[w ^ shift for w in words]]) % PRIME


def enumerate_cuts(rays):
    cols = columns()
    good = []
    for shift, mask, phase in signed_paulis():
        c = small_columns(cols, shift, mask, phase)
        for a, b in combinations(range(8), 2):
            q = quotient(c, rays, a, b)
            if q is not None:
                break
        else:
            continue
        normalized_q = normalized(q)
        if normalized_q is None:
            continue
        buckets = {}
        for j, row in enumerate(normalized_q):
            buckets.setdefault(tuple(row), []).append(j)
        if all(len(bucket) <= 2 or rank(rays[bucket]) <= 2 for bucket in buckets.values()):
            good.append((shift, mask, phase, a, b))
    return good


def atlas_rows(rays):
    forms = tuple((j, k, r) for j in range(8) for k in range(8) for r in FORM_ROOTS)
    for ray in rays:
        code = sum(DIGITS[int(value)] << (3*j) for j, value in enumerate(ray))
        mask = sum(1 << f for f, (j, k, r) in enumerate(forms)
                   if (int(ray[j]) - r*int(ray[k])) % PRIME == 0)
        yield f"({code}, {mask})"


def measurement_rows(measurements):
    cols = columns()
    for shift, mask, phase, a, b in measurements:
        c = small_columns(cols, shift, mask, phase)
        packed = sum(int(value) * PRIME**i for i, value in enumerate(c.T.flat))
        row = (shift, mask, phase, a, b, packed)
        yield "⟨" + ", ".join(map(str, row)) + "⟩"


def print_chunks(rows, prefix, lean_type, size):
    rows = list(rows)
    names = []
    for start in range(0, len(rows), size):
        name = f"{prefix}{start // size}"
        chunk = ",\n  ".join(rows[start:start+size])
        print(f"private def {name} : List {lean_type} := [\n  {chunk}]\n")
        names.append(name)
    return ", ".join(names)


def main():
    parser = argparse.ArgumentParser(description="Generate exact Lean certificate tables")
    parser.add_argument("--lean", action="store_true", help="emit Lean table declarations")
    args = parser.parse_args()

    rays = np.unique(normalized(ROOTS[atlas(3)]), axis=0)
    good = enumerate_cuts(rays)
    measurements = [c for c in good if c[0] + 16*c[1] in LABEL_SPACE]
    assert len(good) == 442
    assert len(measurements) == 62
    assert len({c[0] + 16*c[1] for c in measurements}) == 31

    if args.lean:
        ray_names = print_chunks(atlas_rows(rays), "rayChunk", "RayRow", 24)
        print(f"private def rayChunks : List (List RayRow) := [\n  {ray_names}]\n")
        cut_names = print_chunks(measurement_rows(measurements), "measurements", "Measurement", 2)
        print(f"private def measurements : List (List Measurement) := [\n  {cut_names}]")
    else:
        candidates = np.unique(normalized(ROOTS[atlas(4)]), axis=0)
        survives = np.ones(len(candidates), dtype=bool)
        for shift, mask, phase, _, _ in measurements:
            moved = candidates[:, np.arange(16) ^ shift]
            fixed = np.all(moved * action(shift, mask, phase) % PRIME == candidates, axis=1)
            survives &= ~fixed
        print(f"{len(good)} exclusion measurements, {len(measurements)} used in Lean")
        print(f"{len(rays)} three-qubit rays, {int(survives.sum())} surviving four-qubit rays")


if __name__ == "__main__":
    main()
