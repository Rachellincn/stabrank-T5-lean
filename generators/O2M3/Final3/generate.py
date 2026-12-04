from collections import Counter, defaultdict
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / 'Final1'))
from certificate import ANCHORS, PRIME, code, decode, dependency, orbit, orbit_steps, pack, project, rank, subtract


def parity(which):
    return tuple(pow(256, index.bit_count() // 2, PRIME) if index.bit_count() % 2 == which else 0
                 for index in range(32))


def reduce_ket(vector):
    def reduce_plane(ket):
        return subtract(subtract(ket, ket[0], parity(0)), ket[1], parity(1))

    vector = reduce_plane(vector)
    generator = reduce_plane(decode(ANCHORS[3]))
    return subtract(vector, vector[3] * pow(generator[3], -1, PRIME), generator)


def groups_for(points, first):
    _, xpos, ypos = points[first]
    groups = defaultdict(list)
    for index, (scale, xcoord, ycoord) in enumerate(points):
        if not scale:
            continue
        if xcoord == xpos:
            key = PRIME
        else:
            key = ((ycoord - ypos) * pow((xcoord - xpos) % PRIME, -1, PRIME)) % PRIME
        groups[key].append(index)
    return dict(sorted(groups.items()))


def find_projection(rays):
    rng = Random(1729)
    reduced = list(map(reduce_ket, rays))
    assert not any(reduce_ket(decode(ANCHORS[3])))
    for attempt in range(40):
        rows = [tuple(rng.randrange(PRIME) for _ in range(32)) for _ in range(3)]
        images = [project(vector, rows) for vector in reduced]
        if any(not image[0] and any(image) for image in images):
            continue
        points = [(scale, xcoord * pow(scale, -1, PRIME) % PRIME,
                   ycoord * pow(scale, -1, PRIME) % PRIME) if scale else (0, 0, 0)
                  for scale, xcoord, ycoord in images]
        if len({xpos for scale, xpos, _ in points if scale}) != len(
                {(xpos, ypos) for scale, xpos, ypos in points if scale}):
            continue
        common = [index for index, (scale, _, _) in enumerate(points) if not scale]
        partitions = [groups_for(points, first) for first in range(len(points))]
        parallel = [[index for index in group if points[index][1:] == points[first][1:]]
                    for first, partition in enumerate(partitions)
                    for key, group in partition.items() if key == PRIME]
        print('try', attempt, 'zero', common, 'parallel', Counter(map(len, parallel)),
              file=sys.stderr)
        exceptional = set()
        for first, partition in enumerate(partitions):
            if not partition:
                continue
            same = [index for index, point in enumerate(points) if point[0] and point[1:] == points[first][1:]]
            for key, group in partition.items():
                indices = tuple(sorted(common + group + (same if key != PRIME else [])))
                if len(indices) > 4:
                    exceptional.add(indices)
        failures = [group for group in exceptional if rank(rays[index] for index in group) > 4]
        print('exceptions', len(exceptional), 'failures', failures[:6], file=sys.stderr)
        if not failures:
            return rows, points, common, partitions, sorted(exceptional)
    raise ValueError('projection search exhausted')


def pencil_words(points, partitions):
    for first, partition in enumerate(partitions):
        entries = []
        for key, members in partition.items():
            entries.extend((key << 8) + member for member in members
                           if points[member][1:] != points[first][1:])
        yield (pack(entries, 25) << 8) + len(entries)


if __name__ == '__main__':
    rays = orbit()
    assert len(rays) == 224
    rows, points, common, partitions, exceptions = find_projection(rays)
    assert common == [151]
    swaps, flips = orbit_steps(rays)
    adjacent = [0, 4, 7, 9]
    initial = [rays.index(decode(anchor)) for anchor in ANCHORS]
    weights = [project(reduce_ket(tuple(int(index == coord) for index in range(32))), rows)
               for coord in range(32)]

    def emit_array(name, values, chunk=5):
        print(f'private def {name} : Array Nat := #[')
        for start in range(0, len(values), chunk):
            line = ', '.join(map(hex, values[start:start + chunk]))
            print('  ' + line + (',' if start + chunk < len(values) else ''))
        print(']\n')

    print('*** Begin Patch\n*** Update File: LeanWorkspace/Proofs/O2M3/Final3.lean\n@@')
    if '--pencils' in sys.argv:
        print('-private def pencilWords : Array Nat := #[]')
        print('+private def pencilWords : Array Nat := #[')
        for value in pencil_words(points, partitions):
            print(f'+  {value:#x},')
        print('+]\n*** End Patch')
        sys.exit()
    print('-private def rayWords : Array Nat := #[]')
    import io
    from contextlib import redirect_stdout
    data = io.StringIO()
    with redirect_stdout(data):
        emit_array('rayWords', list(map(code, rays)), 4)
        emit_array('initialRays', initial, 7)
        emit_array('swapWords', [pack([row[index] for index in adjacent], 10) for row in swaps])
        emit_array('flipWords', [pack(row, 10) for row in flips])
        emit_array('dualWords', [pack(row, 17) for row in weights])
        emit_array('pointWords', [pack(row, 17) for row in points])
        print('private def exceptions : List RankCertificate := [')
        for index, group in enumerate(exceptions):
            basis, deps = dependency(rays, group)
            mask = hex(sum(1 << member for member in group))
            deps = ', '.join(f'({member}, {coefficients})' for member, coefficients in deps)
            print(f'  ⟨{mask}, {basis}, [{deps}]⟩' + (',' if index + 1 < len(exceptions) else ''))
        print(']')
    for line in data.getvalue().splitlines():
        print('+' + line)
    print('*** End Patch')
