from collections import defaultdict
from itertools import combinations, permutations
from random import Random


PRIME = 65537
POWERS = (1, 256, 65536, 65281)
ANCHORS = (
    (2147483648, 0, 0), (528384, 0, 0), (528384, 524288, 524288),
    (4294967295, 2523490710, 394165992), (4294967295, 2523490710, 2165774206),
    (4294967295, 16776960, 3900801512), (4294967295, 2857719210, 1115783490),
)
COLLAPSED = {31, 33, 34, 35}
SWAPS = list(combinations(range(5), 2))


def decode(code):
    support, low, high = code
    return tuple(POWERS[((low >> point) & 1) + 2 * ((high >> point) & 1)]
                 if (support >> point) & 1 else 0 for point in range(32))


def normalize(vector):
    leading = next((value for value in vector if value), 0)
    if not leading:
        return vector
    inverse = pow(leading, -1, PRIME)
    return tuple(value * inverse % PRIME for value in vector)


def orbit():
    rays = set()
    for anchor in map(decode, ANCHORS):
        for perm in permutations(range(5)):
            points = [sum(((point >> perm[index]) & 1) << index for index in range(5))
                      for point in range(32)]
            for flip in range(32):
                rays.add(normalize(tuple(
                    POWERS[(point & flip).bit_count() % 4] * anchor[points[point ^ flip]] % PRIME
                    for point in range(32))))
    return sorted(rays)


def subtract(vector, scalar, row):
    return tuple((value - scalar * entry) % PRIME for value, entry in zip(vector, row))


def parity_column(parity):
    return tuple(POWERS[point.bit_count() // 2] if point.bit_count() % 2 == parity else 0
                 for point in range(32))


def quotient(vector):
    for pivot, row in ((0, parity_column(0)), (1, parity_column(1)), (12, decode(ANCHORS[1]))):
        vector = subtract(vector, vector[pivot], row)
    return vector


def project(vector, rows):
    return tuple(sum(left * right for left, right in zip(vector, row)) % PRIME for row in rows)


def rank(vectors):
    basis = {}
    for vector in vectors:
        for pivot, row in sorted(basis.items()):
            vector = subtract(vector, vector[pivot], row)
        if any(vector):
            normalized = normalize(vector)
            basis[next(index for index, value in enumerate(normalized) if value)] = normalized
    return len(basis)


def projection(rays, quotients, retained):
    rng = Random(271828)
    classes = [normalize(vector) for vector in quotients]
    while True:
        rows = [tuple(rng.randrange(PRIME) for _ in range(32)) for _ in range(3)]
        images = [normalize(project(vector, rows)) for vector in quotients]
        if any(any(vector) and image[0] != 1 for vector, image in zip(quotients, images)):
            continue
        if len({(image[0], image[1]) for image in images}) != len(set(classes)):
            continue
        groups = {
            tuple(sorted(common + members))
            for _, common, lines in pencils(images, retained)
            for members in lines.values()
            if len(common) + len(members) > 4
        }
        if all(rank(rays[index] for index in group) <= 4 for group in groups):
            return rows, images, sorted(groups)


def pencils(images, retained):
    for first, (nonzero, xcoord, ycoord) in enumerate(images):
        if not nonzero or first not in retained:
            continue
        common = []
        lines = defaultdict(list)
        for second in retained:
            target, xpos, ypos = images[second]
            if not target or xpos == xcoord:
                common.append(second)
                continue
            slope = ((ypos - ycoord) * pow(xpos - xcoord, -1, PRIME)) % PRIME
            lines[slope].append(second)
        yield first, common, lines


def code(vector):
    support, low, high = 0, 0, 0
    for index, value in enumerate(vector):
        if value:
            exponent = POWERS.index(value)
            support |= 1 << index
            low |= (exponent & 1) << index
            high |= (exponent >> 1) << index
    return support | (low << 32) | (high << 64)


def orbit_steps(rays):
    indices = {ray: index for index, ray in enumerate(rays)}

    def step(vector):
        return indices[normalize(vector)] + 256 * POWERS.index(next(value for value in vector if value))

    swaps = []
    flips = []
    for ray in rays:
        swaps.append([
            step(tuple(ray[point ^ ((((point >> left) ^ (point >> right)) & 1) *
                                     ((1 << left) + (1 << right)))] for point in range(32)))
            for left, right in SWAPS
        ])
        flips.append([
            step(tuple(POWERS[(point >> pos) & 1] * ray[point ^ (1 << pos)] % PRIME
                       for point in range(32)))
            for pos in range(5)
        ])
    return swaps, flips


def dependency(rays, group):
    basis = []
    for index in group:
        if rank(rays[member] for member in basis + [index]) > len(basis):
            basis.append(index)
    echelon = {}
    for column, member in enumerate(basis):
        vector = tuple(rays[member]) + tuple(int(index == column) for index in range(len(basis)))
        for pivot, row in sorted(echelon.items()):
            vector = subtract(vector, vector[pivot], row)
        pivot = next(index for index, value in enumerate(vector) if value)
        scale = pow(vector[pivot], -1, PRIME)
        echelon[pivot] = tuple(value * scale % PRIME for value in vector)
    dependents = []
    for member in group:
        if member not in basis:
            vector = tuple(rays[member]) + (0,) * len(basis)
            for pivot, row in sorted(echelon.items()):
                vector = subtract(vector, vector[pivot], row)
            assert not any(vector[:32])
            dependents.append((member, [(-value) % PRIME for value in vector[32:]]))
    return basis, dependents


def pack(values, bits):
    return sum(value << (bits * index) for index, value in enumerate(values))


def lean_list(values):
    return '[' + ', '.join(map(str, values)) + ']'


def lean_array(values):
    return '#' + lean_list(values)


def array_decl(name, values, render=str, chunk=1, typ='Nat'):
    print(f'private def {name} : Array {typ} := #[')
    for start in range(0, len(values), chunk):
        line = ', '.join(map(render, values[start:start + chunk]))
        print('  ' + line + (',' if start + chunk < len(values) else ''))
    print(']\n')


def emit():
    rays = orbit()
    quotients = list(map(quotient, rays))
    retained = [index for index in range(224) if index not in COLLAPSED]
    rows, images, groups = projection(rays, quotients, retained)
    assert len(rays) == 224
    assert [index for index, vector in enumerate(quotients) if not any(vector)] == [32]
    swaps, flips = orbit_steps(rays)
    array_decl('rayWords', list(map(code, rays)), hex, 4)
    array_decl('initialRays', [rays.index(normalize(decode(anchor))) for anchor in ANCHORS], chunk=7)
    array_decl('swapWords', [pack(row, 10) for row in swaps], hex, 5)
    array_decl('flipWords', [pack(row, 10) for row in flips], hex, 5)
    dual = [project(quotient(tuple(int(index == pos) for index in range(32))), rows)
            for pos in range(32)]
    array_decl('projectionWords', [pack(coord, 17) for coord in zip(*dual)], hex)
    array_decl('pointWords', [pack((project(vector, rows)[0], image[1], image[2]), 17)
                             for vector, image in zip(quotients, images)], hex, 5)
    entries = [0] * 224
    lengths = [0] * 224
    for first, _, lines in pencils(images, retained):
        flat = [(slope << 8) + index for slope, members in sorted(lines.items()) for index in members]
        entries[first] = pack(flat, 25)
        lengths[first] = len(flat)
    array_decl('pencilWords', [entries[start:start + 16] for start in range(0, 224, 16)],
               lambda block: '#[\n    ' + ',\n    '.join(map(hex, block)) + '\n  ]',
               typ='(Array Nat)')
    array_decl('pencilLengths', [pack(lengths[start:start + 16], 8) for start in range(0, 224, 16)],
               hex, 4)
    print('private def exceptions : List (List (Fin 224) × List (Fin 224 × List F)) := [')
    for group in groups:
        basis, dependents = dependency(rays, group)
        deps = ', '.join(f'({index}, {lean_list(weights)})' for index, weights in dependents)
        print(f'  ({lean_list(basis)}, [{deps}])' + (',' if group != groups[-1] else ''))
    print(']')


if __name__ == '__main__':
    emit()
