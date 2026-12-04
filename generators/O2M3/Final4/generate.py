from collections import defaultdict
from pathlib import Path
from random import Random
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / 'Final1'))
from certificate import (
    ANCHORS, PRIME, array_decl, decode, dependency, lean_list, orbit, pack,
    parity_column, project, rank, subtract,
)


def remove_columns(vector):
    vector = subtract(vector, vector[0], parity_column(0))
    return subtract(vector, vector[1], parity_column(1))


def projection_data(rays):
    anchor = remove_columns(decode(ANCHORS[4]))
    pivot = next(index for index, value in enumerate(anchor) if value)
    inverse = pow(anchor[pivot], -1, PRIME)

    def reduce(vector):
        vector = remove_columns(vector)
        return subtract(vector, vector[pivot] * inverse, anchor)

    unit_vectors = [reduce(tuple(int(row == col) for row in range(32)))
                    for col in range(32)]
    reduced = list(map(reduce, rays))
    rng = Random(1729)
    for _ in range(100):
        rows = [tuple(rng.randrange(PRIME) for _ in range(32)) for _ in range(3)]
        images = [project(vector, rows) for vector in reduced]
        if any(not image[0] and any(image) for image in images):
            continue
        points = [(scale, xpos * pow(scale, -1, PRIME) % PRIME,
                   ypos * pow(scale, -1, PRIME) % PRIME) if scale else (0, 0, 0)
                  for scale, xpos, ypos in images]
        needed = []
        orders = []
        for first, (scale, xpos, ypos) in enumerate(points):
            common = []
            groups = defaultdict(list)
            for index, (target, xcoord, ycoord) in enumerate(points):
                if not target or xpos == xcoord:
                    common.append(index)
                else:
                    slope = (ycoord - ypos) * pow((xcoord - xpos) % PRIME, -1, PRIME) % PRIME
                    groups[slope].append(index)
            groups = sorted(groups.items())
            orders.append([(0, index) for index in common] +
                          [(slope, index) for slope, members in groups for index in members])
            oversized = {members[0]: tuple(sorted(common + members)) for _, members in groups
                         if scale and len(common) + len(members) > 4}
            if len(common) > 4:
                oversized[first] = tuple(common)
            needed.append(oversized)
        exceptions = sorted({group for entries in needed for group in entries.values()})
        if all(rank(rays[index] for index in group) <= 4 for group in exceptions):
            weights = list(zip(*(project(vector, rows) for vector in unit_vectors)))
            tags = {group: index for index, group in enumerate(exceptions)}
            tag_rows = [pack((1 + tags[entries[idx]] if idx in entries else 0
                              for idx in range(len(rays))), 9) for entries in needed]
            return weights, points, exceptions, tag_rows, orders
    raise RuntimeError('no projection passed the rank checks')


def emit():
    rays = orbit()
    assert len(rays) == 224
    weights, points, exceptions, tags, orders = projection_data(rays)
    array_decl('projectionWords', [pack(row, 17) for row in weights], hex, 1)
    array_decl('pointWords', [pack(point, 17) for point in points], hex, 5)
    print('private abbrev Certificate := List RayIndex × List (RayIndex × List F)\n')
    print(f'private abbrev CertificateIndex := Fin {len(exceptions)}\n')
    print('private def certificates : Array Certificate := #[')
    for index, group in enumerate(exceptions):
        basis, dependents = dependency(rays, group)
        deps = ', '.join(f'({idx}, {lean_list(coeffs)})' for idx, coeffs in dependents)
        print(f'  ({lean_list(basis)}, [{deps}])' + (',' if index + 1 < len(exceptions) else ''))
    print(']\n')
    array_decl('certificateTags', tags, hex, 2)
    common = [[idx for _, idx in order if not points[idx][0] or points[idx][1] == points[first][1]]
              for first, order in enumerate(orders)]
    array_decl('commonTable', common, lean_list, 8, typ='(List RayIndex)')
    array_decl('orderedWords', [pack((slope * 256 + idx for slope, idx in order), 25)
                               for order in orders], hex, 1)
    array_decl('inverseOrders', [pack((pos for pos, _ in sorted(enumerate(order), key=lambda item: item[1][1])), 8)
                                 for order in orders], hex, 1)


if __name__ == '__main__':
    emit()
