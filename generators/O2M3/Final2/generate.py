import itertools
import sys

import numpy as np


prime = 65537
codes = [(2147483648, 0, 0), (528384, 0, 0), (528384, 524288, 524288),
         (4294967295, 2523490710, 394165992), (4294967295, 2523490710, 2165774206),
         (4294967295, 16776960, 3900801512), (4294967295, 2857719210, 1115783490)]
roots = np.array([1, 256, prime - 1, prime - 256, 0], dtype=np.int64)


def normalize(vector):
    head = next((digit for digit in vector if digit != 4), 0)
    return tuple(4 if digit == 4 else (digit - head) % 4 for digit in vector)


def rotate(vector, permutation, flips, normalized=True):
    rotated = []
    for point in range(32):
        shifted = point ^ flips
        source = sum(((shifted >> permutation[coord]) & 1) << coord for coord in range(5))
        digit = vector[source]
        rotated.append(4 if digit == 4 else (digit + (flips & point).bit_count()) % 4)
    return normalize(rotated) if normalized else tuple(rotated)


def pack(vector):
    return sum(digit << (3 * coord) for coord, digit in enumerate(vector))


def orbit():
    anchors = [tuple(((low >> coord) & 1) + 2 * ((high >> coord) & 1)
                     if (support >> coord) & 1 else 4 for coord in range(32))
               for support, low, high in codes]
    rays = sorted({rotate(anchor, permutation, flips)
                   for anchor in anchors for permutation in itertools.permutations(range(5))
                   for flips in range(32)}, key=pack)
    return anchors, rays


def normalize_rows(vectors):
    leading = vectors[np.arange(len(vectors)), np.argmax(vectors != 0, axis=1)]
    inverses = np.array([pow(int(entry), -1, prime) if entry else 0 for entry in leading])
    return vectors * inverses[:, None] % prime


def row_basis(vectors):
    remaining = vectors.copy()
    chosen = []
    for index in range(len(vectors)):
        row = remaining[index]
        positions = np.flatnonzero(row)
        if len(positions):
            chosen.append(index)
            pivot = positions[0]
            factor = pow(int(row[pivot]), -1, prime)
            remaining[index + 1:] = (remaining[index + 1:] -
                (remaining[index + 1:, pivot] * factor % prime)[:, None] * row) % prime
    return chosen


def quotient_matrix(anchors):
    parity = np.array([[roots[coord.bit_count() // 2] if coord.bit_count() % 2 == column else 0
                        for coord in range(32)] for column in range(2)])
    reduced = np.eye(32, dtype=np.int64)
    reduced = (reduced - reduced[:, :2] @ parity) % prime
    return (reduced - reduced[:, [12]] * roots[np.array(anchors[2])]) % prime


def projection_weights(anchors):
    moments = np.array([[pow(coord + 1, degree, prime) for degree in range(6)] for coord in range(32)])
    return quotient_matrix(anchors) @ moments % prime


def signatures_of(rays, anchors):
    return roots[np.array(rays)] @ projection_weights(anchors) % prime


def lean_patch():
    anchors, rays = orbit()
    signatures = signatures_of(rays, anchors)
    actions = []
    for index in range(4):
        permutation = list(range(5))
        permutation[index], permutation[index + 1] = permutation[index + 1], permutation[index]
        actions.append((permutation, 0))
    actions += [(list(range(5)), 1 << index) for index in range(5)]
    witness = []
    ray_index = {ray: index for index, ray in enumerate(rays)}
    for permutation, flips in actions:
        row = []
        for ray in rays:
            rotated = rotate(ray, permutation, flips, normalized=False)
            row.append((ray_index[normalize(rotated)], next(digit for digit in rotated if digit != 4)))
        witness.append(row)

    print('*** Begin Patch\n*** Update File: LeanWorkspace/Proofs/O2M3/Final2.lean')
    print('@@\n-private def anchorCodes : Array ℕ := #[]')
    print('+private def anchorCodes : Array ℕ := #[' + ', '.join(str(pack(a)) for a in anchors) + ']')
    print('@@\n-private def rayTable : Array (ℕ × ℕ) := #[]')
    print('+private def rayTable : Array (ℕ × ℕ) := #[')
    for index, ray in enumerate(rays):
        packed = sum(int(value) << (17 * coord) for coord, value in enumerate(signatures[index]))
        print(f'+  ({pack(ray)}, {packed})' + (',' if index + 1 < len(rays) else ']'))
    print('@@\n-private def orbitTable : Array (Array (ℕ × ℕ)) := #[]')
    print('+private def orbitTable : Array (Array (ℕ × ℕ)) := #[')
    for index, row in enumerate(witness):
        print('+  #[')
        for first in range(0, len(row), 8):
            print('+    ' + ', '.join(str(pair) for pair in row[first:first+8]) +
                  (',' if first + 8 < len(row) else '],' if index + 1 < len(witness) else ']]'))
    print('@@\n-private def weights : Array (Array ℕ) := #[]')
    print('+private def weights : Array (Array ℕ) := #[')
    for index, row in enumerate(projection_weights(anchors).T):
        print('+  #[' + ', '.join(str(value) for value in row) + ('],' if index < 5 else ']]'))
    print('*** End Patch')


def order_patch():
    anchors, rays = orbit()
    signatures = signatures_of(rays, anchors)
    print('*** Begin Patch\n*** Update File: LeanWorkspace/Proofs/O2M3/Final2.lean')
    print('@@\n-private def orderTable : Array ℕ := #[]')
    print('+private def orderTable : Array ℕ := #[')
    for index, base in enumerate(signatures):
        pivot = 0 if base[0] else 1
        projected = (base[pivot] * signatures - signatures[:, [pivot]] * base) % prime
        leading = projected[np.arange(len(rays)), np.argmax(projected != 0, axis=1)]
        preferred = [pow(int(value), -1, prime) if value else 0 for value in leading]
        normalized = projected * np.array(preferred)[:, None] % prime
        order = sorted(range(len(rays)), key=lambda neighbor: tuple(normalized[neighbor]))
        packed = sum((neighbor + (preferred[neighbor] << 8)) << (25 * position)
                     for position, neighbor in enumerate(order))
        print(f'+  {packed}' + (',' if index + 1 < len(rays) else ']'))
    print('*** End Patch')


def main():
    anchors, rays = orbit()
    vectors = roots[np.array(rays)]
    quotient = vectors @ quotient_matrix(anchors) % prime
    pairs = 0
    maximum = 0
    for index, base in enumerate(quotient):
        positions = np.flatnonzero(base)
        if not len(positions):
            continue
        pivot = positions[0]
        projected = (quotient * base[pivot] - quotient[:, [pivot]] * base) % prime
        buckets = {}
        for neighbor, key in enumerate(normalize_rows(projected)):
            buckets.setdefault(tuple(key), []).append(neighbor)
        zero = buckets.pop((0,) * quotient.shape[1])
        for bucket in buckets.values():
            partners = sum(neighbor > index for neighbor in bucket)
            if partners:
                pairs += partners
                maximum = max(maximum, len(row_basis(vectors[zero + bucket])))
    print(f'{len(rays)} rays, {pairs} full-rank unordered pairs, maximum intersection rank {maximum}')


if __name__ == '__main__':
    if sys.argv[1:] == ['--lean-patch']:
        lean_patch()
    elif sys.argv[1:] == ['--order-patch']:
        order_patch()
    else:
        main()
