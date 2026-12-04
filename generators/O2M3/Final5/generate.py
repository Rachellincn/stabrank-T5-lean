from collections import defaultdict
from pathlib import Path
from random import Random
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / 'Final1'))
from certificate import (
    ANCHORS, POWERS, PRIME, array_decl, decode, dependency, lean_list, orbit,
    orbit_steps, pack, parity_column, project, rank, subtract,
)


def emit_orbit(rays):
    digits = {value: exponent + 1 for exponent, value in enumerate(POWERS)} | {0: 0}
    array_decl('rayCodes', [pack((digits[value] for value in ray), 3) for ray in rays], str, 4)
    array_decl('anchorCodes', [rays.index(decode(anchor)) for anchor in ANCHORS], str, 7)
    swaps, flips = orbit_steps(rays)

    def encode_step(step):
        exponent, index = divmod(step, 256)
        return exponent * len(rays) + index

    array_decl('swapCodes', [pack((encode_step(row[pos]) for pos in (0, 4, 7, 9)), 10)
                             for row in swaps], str, 6)
    array_decl('flipCodes', [pack(map(encode_step, row), 10) for row in flips], str, 6)


def projection_data(rays):
    even, odd = (parity_column(parity) for parity in range(2))

    def remove_columns(vector):
        vector = subtract(vector, vector[0], even)
        return subtract(vector, vector[1], odd)

    anchor = remove_columns(decode(ANCHORS[5]))
    pivot = next(index for index, value in enumerate(anchor) if value)
    inverse = pow(anchor[pivot], -1, PRIME)

    def reduce(vector):
        vector = remove_columns(vector)
        return subtract(vector, vector[pivot] * inverse, anchor)

    reduced_rays = [reduce(ray) for ray in rays]
    reduced_units = [reduce(tuple(int(row == col) for row in range(32))) for col in range(32)]
    rng = Random(1729)
    for _ in range(100):
        rows = [tuple(rng.randrange(PRIME) for _ in range(32)) for _ in range(3)]
        images = [project(ray, rows) for ray in reduced_rays]
        if any(scale == 0 and (xcoord or ycoord) for scale, xcoord, ycoord in images):
            continue
        points = []
        for scale, xcoord, ycoord in images:
            inverse_scale = pow(scale, -1, PRIME) if scale else 0
            points.append((scale, xcoord * inverse_scale % PRIME, ycoord * inverse_scale % PRIME))

        orders = []
        needed = []
        for first, (scale, xpos, ypos) in enumerate(points):
            common = []
            groups = defaultdict(list)
            for index, (target, xcoord, ycoord) in enumerate(points):
                if not target or xpos == xcoord:
                    common.append(index)
                else:
                    slope = (ycoord - ypos) * pow((xcoord - xpos) % PRIME, -1, PRIME) % PRIME
                    groups[slope].append(index)
            ordered_groups = sorted(groups.items())
            orders.append([(0, index) for index in common] +
                          [(slope, index) for slope, members in ordered_groups for index in members])
            oversized = {members[0]: tuple(sorted(common + members)) for members in groups.values()
                         if scale and len(common) + len(members) > 4}
            if len(common) > 4:
                oversized[first] = tuple(common)
            needed.append(oversized)

        exceptions = sorted({group for row in needed for group in row.values()})
        if all(rank(rays[index] for index in group) <= 4 for group in exceptions):
            weights = list(zip(*(project(vector, rows) for vector in reduced_units)))
            tags = {group: tag for tag, group in enumerate(exceptions, start=1)}
            tag_rows = [pack((tags[row[idx]] if idx in row else 0 for idx in range(len(rays))), 9)
                        for row in needed]
            return weights, points, exceptions, tag_rows, orders

    raise RuntimeError('no projection passed the rank checks')


def emit_projection(rays):
    weights, points, exceptions, tags, orders = projection_data(rays)
    array_decl('projectionWords', [pack(row, 17) for row in weights], hex)
    array_decl('pointWords', [pack(point, 17) for point in points], hex, 5)
    print('private abbrev Certificate := List RayIndex × List (RayIndex × List F)\n')
    print(f'private abbrev CertificateIndex := Fin {len(exceptions)}\n')
    print('private def certificates : Array Certificate := #[')
    for group in exceptions:
        basis, dependents = dependency(rays, group)
        deps = ', '.join(f'({index}, {lean_list(coeffs)})' for index, coeffs in dependents)
        print(f'  ({lean_list(basis)}, [{deps}]),')
    print(']\n')
    array_decl('certificateTags', tags, hex, 2)
    common_rows = [[index for index, (scale, xpos, _) in enumerate(points)
                    if not scale or xpos == first_x] for _, first_x, _ in points]
    array_decl('commonTable', common_rows, lean_list, 8, typ='(List RayIndex)')
    array_decl('orderedWords', [pack((slope * 256 + index for slope, index in order), 25)
                               for order in orders], hex)
    array_decl('inverseOrders', [pack((pos for pos, _ in sorted(enumerate(order),
                                                              key=lambda item: item[1][1])), 8)
                                 for order in orders], hex)


if __name__ == '__main__':
    rays = orbit()
    assert len(rays) == 224
    emit_orbit(rays)
    emit_projection(rays)
