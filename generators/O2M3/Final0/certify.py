import argparse
from collections import defaultdict
from itertools import permutations
from random import Random

import numpy as np


PRIME = 65537
PHASE = [1, 256, 65536, 65281]
CODES = [
    (2147483648, 0, 0), (528384, 0, 0), (528384, 524288, 524288),
    (4294967295, 2523490710, 394165992), (4294967295, 2523490710, 2165774206),
    (4294967295, 16776960, 3900801512), (4294967295, 2857719210, 1115783490),
]
ANCHORS = [
    tuple(PHASE[((low >> point) & 1) + 2 * ((high >> point) & 1)]
          if (support >> point) & 1 else 0 for point in range(32))
    for support, low, high in CODES
]


def normalize(ray):
    unit = pow(int(next(value for value in ray if value)), -1, PRIME)
    return tuple(int(value) * unit % PRIME for value in ray)


def permute(ray, perm):
    return tuple(ray[sum(((point >> perm[bit]) & 1) << bit for bit in range(5))]
                 for point in range(32))


def flip(ray, mask):
    return tuple(ray[point ^ mask] * PHASE[(point & mask).bit_count() % 4] % PRIME
                 for point in range(32))


def quotient(ray):
    return tuple((value - ray[point.bit_count() % 2] * PHASE[point.bit_count() // 2]) % PRIME
                 if point not in (0, 1, 31) else 0 for point, value in enumerate(ray))


def rank(rows):
    reduced = []
    for row in rows:
        residual = np.array(row, dtype=np.int64)
        for pivot, basis in reduced:
            residual = (residual - residual[pivot] * basis) % PRIME
        if any(residual):
            pivot = next(index for index, value in enumerate(residual) if value)
            reduced.append((pivot, residual * pow(int(residual[pivot]), -1, PRIME) % PRIME))
    return len(reduced)


def combination(rows, target):
    reduced = []
    for index, row in enumerate(rows):
        residual = np.array(row, dtype=np.int64)
        coeffs = np.array([int(index == pos) for pos in range(len(rows))], dtype=np.int64)
        for pivot, vec, vec_coeffs in reduced:
            scale = residual[pivot]
            residual = (residual - scale * vec) % PRIME
            coeffs = (coeffs - scale * vec_coeffs) % PRIME
        if any(residual):
            pivot = next(pos for pos, value in enumerate(residual) if value)
            scale = pow(int(residual[pivot]), -1, PRIME)
            reduced.append((pivot, residual * scale % PRIME, coeffs * scale % PRIME))
    residual = np.array(target, dtype=np.int64)
    coeffs = np.zeros(len(rows), dtype=np.int64)
    for pivot, vec, vec_coeffs in reduced:
        scale = residual[pivot]
        residual = (residual - scale * vec) % PRIME
        coeffs = (coeffs + scale * vec_coeffs) % PRIME
    assert not any(residual)
    return sum(int(value) << (17 * pos) for pos, value in enumerate(coeffs))


def packed_array(name, values, chunk=8):
    print(f'private def {name} : Array Nat := #[\n  ', end='')
    print(',\n  '.join(', '.join(map(str, values[start:start + chunk]))
                       for start in range(0, len(values), chunk)), end='')
    print(']\n')


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('mode', choices=['orbit', 'buckets', 'rows'])
    mode = parser.parse_args().mode
    perms = list(permutations(range(5)))
    rays = sorted({normalize(flip(permute(anchor, perm), mask))
                   for anchor in ANCHORS for perm in perms for mask in range(32)})
    assert len(rays) == 224 and rays[0] == ANCHORS[0]
    ray_ids = {ray: index for index, ray in enumerate(rays)}
    if mode == 'orbit':
        alphabet = [0] + PHASE
        packed_array('rayCodes', [sum(alphabet.index(value) << (3 * pos) for pos, value in enumerate(ray))
                                  for ray in rays], 4)
        packed_array('anchorCodes', [ray_ids[normalize(ray)] + 224 * PHASE.index(next(x for x in ray if x))
                                     for ray in ANCHORS])
        swaps = [tuple(pos + 1 if pos == col else pos - 1 if pos == col + 1 else pos
                       for pos in range(5)) for col in range(4)]
        for name, actions in [('swapCodes', [lambda ray, perm=perm: permute(ray, perm) for perm in swaps]),
                              ('flipCodes', [lambda ray, col=col: flip(ray, 1 << col) for col in range(5)])]:
            entries = [0] * len(rays)
            for col, action in enumerate(actions):
                for index, ray in enumerate(rays):
                    transformed = action(ray)
                    scalar = PHASE.index(next(value for value in transformed if value))
                    entries[index] |= (ray_ids[normalize(transformed)] + 224 * scalar) << (10 * col)
            packed_array(name, entries, 6)
        return

    projected = [np.array(quotient(ray)) for ray in rays]
    exact_buckets = {}
    for index, pivot_vec in enumerate(projected):
        if index == 0:
            continue
        pivot = next(k for k, value in enumerate(pivot_vec) if value)
        buckets = defaultdict(list)
        for other, other_vec in enumerate(projected):
            residual = (other_vec * pivot_vec[pivot] - other_vec[pivot] * pivot_vec) % PRIME
            key = normalize(residual) if any(residual) else None
            buckets[key].append(other)
        exact_buckets[index] = buckets
    rng = Random(256)
    while True:
        points = rng.sample(range(2, PRIME), 4)
        weights = np.array([[pow(point, pos, PRIME) for pos in range(32)] for point in points]).T
        samples = np.array(projected) @ weights % PRIME
        if any(samples[1:, 0] == 0):
            continue
        rows = {}
        for index, exact in exact_buckets.items():
            residual = (samples * samples[index, 0] - samples[:, 0, None] * samples[index]) % PRIME
            if sum(residual[:, 1] == 0) != len(exact[None]):
                break
            keys = [0 if not base else 1 + (int(rad) * pow(int(base), -1, PRIME) % PRIME) * PRIME
                    + int(last) * pow(int(base), -1, PRIME) % PRIME
                    for _, base, rad, last in residual]
            if len(set(keys)) != len(exact):
                break
            rows[index] = keys
        else:
            break
    if mode == 'rows':
        codes = [0]
        for keys in rows.values():
            groups = defaultdict(list)
            for index, key in enumerate(keys):
                groups[key].append(index)
            code = 0
            for key, members in reversed(sorted(groups.items())):
                assert len(members) < 16 and key < 2**33
                for idx in reversed(members):
                    code = (code << 8) + idx
                code = (code << 37) + (key << 4) + len(members)
            codes.append(code)
        packed_array('rowCodes', [hex(code) for code in codes], 1)
        return
    print('private def samplePoints : Fin 4 → F := ![' + ', '.join(map(str, points)) + ']\n')
    sample_code = sum(int(value) << (17 * pos) for pos, value in enumerate(samples.flat))
    print(f'private def sampleCodes : Nat := {sample_code:#x}\n')
    print('private def exceptional (first : RayIndex) : List GroupCertificate :=')
    print('  match first.val with')
    for index, exact in exact_buckets.items():
        certificates = []
        for key, ids in exact.items():
            if key is None:
                needs_proof = [idx for idx in ids if idx != 0 and idx != index]
                if not needs_proof:
                    continue
                extra = [0, 0]
            else:
                if len(ids) <= 2:
                    continue
                extra = []
                for idx in ids:
                    test = [0, index] + extra + [idx]
                    if rank(rays[which] for which in test) == len(test):
                        extra.append(idx)
                assert len(extra) <= 2
                extra += [0] * (2 - len(extra))
                needs_proof = [idx for idx in ids if idx not in extra]
            gens = [rays[which] for which in [0, index] + extra]
            coefficients = [(idx, combination(gens, rays[idx])) for idx in needs_proof]
            entries = ', '.join(f'({idx}, {coeff})' for idx, coeff in coefficients)
            lookup = min(ids) if key is not None else 0
            certificates.append(f'⟨{lookup}, ({extra[0]}, {extra[1]}), [{entries}]⟩')
        if certificates:
            print(f'  | {index} => [' + ', '.join(certificates) + ']')
    print('  | _ => []\n')


if __name__ == '__main__':
    main()
