from collections import Counter
from itertools import combinations
import sys


PRIME = 65537
IMAG_POWERS = tuple(pow(256, exponent, PRIME) for exponent in range(4))
PLACE_VALUES = tuple(PRIME**index for index in range(16))
BLOCK_SIZE = 256


def magic_parity(point, parity):
    weight = point.bit_count()
    return IMAG_POWERS[weight // 2] if weight % 2 == parity else 0


TARGET = tuple(
    tuple(
        (magic_parity(2 * index, parity) - magic_parity((2 * index) ^ 15, parity))
        % PRIME
        for index in range(16)
    )
    for parity in range(2)
)
EVEN, ODD = TARGET
DETERMINANT = (EVEN[0] * ODD[1] - EVEN[1] * ODD[0]) % PRIME
FIRST = tuple((ODD[1] * even - EVEN[1] * odd) % PRIME for even, odd in zip(*TARGET))
SECOND = tuple((EVEN[0] * odd - ODD[0] * even) % PRIME for even, odd in zip(*TARGET))


def normal_key(values):
    lead = next(value for value in values if value)
    inverse = pow(lead, -1, PRIME)
    return sum((value * inverse % PRIME) * place for value, place in zip(values, PLACE_VALUES))


def entry(pivots, base, directions, linear, cross):
    amplitudes = [0] * 16
    for selection in range(1 << len(pivots)):
        point = base
        phase = 0
        for column, direction in enumerate(directions):
            if selection >> column & 1:
                point ^= direction
                phase += linear >> (2 * column) & 3
                for earlier in range(column):
                    pair = column * (column - 1) // 2 + earlier
                    if selection >> earlier & 1:
                        phase += 2 * (cross >> pair & 1)
        amplitudes[point] = IMAG_POWERS[phase % 4]
    quotient = [
        (DETERMINANT * amplitude - amplitudes[0] * first - amplitudes[1] * second) % PRIME
        for amplitude, first, second in zip(amplitudes, FIRST, SECOND)
    ]
    if not any(quotient):
        raise ValueError((pivots, base, directions, linear, cross))
    return normal_key(quotient), normal_key(amplitudes)


def geometries(pivots):
    dimension = len(pivots)
    bases = [base for base in range(16) if not any(base >> pivot & 1 for pivot in pivots)]
    dirs = [
        code
        for code in range(16**dimension)
        if all(
            (code >> (4 * column + pivot) & 1) == (column == position)
            for column in range(dimension)
            for position, pivot in enumerate(pivots)
        )
    ]
    return [(base, code) for base in bases for code in dirs]


def calculate():
    pivot_lists = [
        pivots for dimension in range(5) for pivots in combinations(range(4), dimension)
    ]
    chart_count = 0
    rows = set()
    for pivots in pivot_lists:
        dimension = len(pivots)
        for base, code in geometries(pivots):
            directions = tuple(code >> (4 * column) & 15 for column in range(dimension))
            for linear in range(4**dimension):
                for cross in range(2 ** (dimension * (dimension - 1) // 2)):
                    rows.add(entry(pivots, base, directions, linear, cross))
                    chart_count += 1
    buckets = Counter(projected for projected, raw in rows)
    assert chart_count == 62480
    assert len(rows) == 36720
    assert max(buckets.values()) == 2
    return sorted(rows)


def lean_list(values):
    return '[' + ', '.join(map(str, values)) + ']'


def lean_pair(pair):
    return f'({pair[0]}, {pair[1]})'


def tree_literal(rows, indent):
    if not rows:
        return '.empty'
    middle = len(rows) // 2
    padding = ' ' * indent
    left = tree_literal(rows[:middle], indent + 2)
    right = tree_literal(rows[middle + 1:], indent + 2)
    if len(rows) == 1:
        return f'.node {lean_pair(rows[0])} .empty .empty'
    return f'.node {lean_pair(rows[middle])}\n{padding}  ({left})\n{padding}  ({right})'


def emit_tree(rows):
    regions = [
        (f'rowBlock{start // BLOCK_SIZE}', start, min(start + BLOCK_SIZE, len(rows)))
        for start in range(0, len(rows), BLOCK_SIZE)
    ]

    def state(end):
        older = f'some {lean_pair(rows[end - 2])}' if end >= 2 else 'none'
        newer = f'some {lean_pair(rows[end - 1])}' if end >= 1 else 'none'
        return f'({older}, {newer})'

    scan_proofs = []

    def emit(name, start, end, body, proof):
        scan_proofs.append((name, start, end, proof))
        yield f'private def {name} : RowTree :=\n  {body}\n'

    for block, start, end in regions:
        yield from emit(block, start, end, tree_literal(rows[start:end], 2), 'by decide +kernel')

    def combine(regions):
        if len(regions) == 1:
            return regions[0]
        middle = len(regions) // 2
        left, start, boundary = yield from combine(regions[:middle])
        right, _, end = yield from combine(regions[middle:])
        name = f'rowIndex{start // BLOCK_SIZE}_{(end + BLOCK_SIZE - 1) // BLOCK_SIZE}'
        yield from emit(
            name, start, end, f'.split {lean_pair(rows[boundary])} {left} {right}',
            f'scanJoin (boundary := {lean_pair(rows[boundary])}) {left}_scan {right}_scan',
        )
        return name, start, end

    root, _, _ = yield from combine(regions)
    yield f'private abbrev rowIndex := {root}\n'
    for name, start, end, proof in scan_proofs:
        yield (f'private theorem {name}_scan :\n'
               f'    scan {state(start)} {name}.rows = some {state(end)} :=\n  {proof}\n')
    yield (f'private theorem rowIndex_scan : scan (none, none) rowIndex.rows = some\n'
           f'    {state(len(rows))} := {root}_scan\n')


def sublists(items):
    if not items:
        return [()]
    return [result for tail in sublists(items[1:]) for result in (tail, (items[0], *tail))]


def emit_atlas():
    pivots_list = sublists(tuple(range(4)))
    for pivot_number, pivots in enumerate(pivots_list):
        d = len(pivots)
        linear_count = 4 ** d
        cross_count = 2 ** (d * (d - 1) // 2)
        geom_per_block = max(1, BLOCK_SIZE // (linear_count * cross_count))
        linears_per_block = min(linear_count, BLOCK_SIZE // cross_count)
        pivot = lean_list(pivots)
        geometry = sorted(geometries(pivots), key=lambda pair: (
            pair[0], tuple(pair[1] >> (4 * index) & 15 for index in range(d)),
        ))
        geom_names = []
        for geom_start in range(0, len(geometry), geom_per_block):
            name = f'geometry{pivot_number}_{geom_start}'
            geom_names.append(name)
            pairs = list(map(lean_pair, geometry[geom_start:geom_start + geom_per_block]))
            lines = [', '.join(pairs[index:index + 8]) for index in range(0, len(pairs), 8)]
            yield f'private def {name} : List Geometry :=\n  [' + ',\n   '.join(lines) + ']\n'
            for linear in range(0, linear_count, linears_per_block):
                yield (f'private theorem {name}_linear{linear} :\n'
                       f'    checkCharts rowIndex {pivot} {name} {linear} {linears_per_block} = true := by\n'
                       '  decide +kernel\n')

            def join_linears(start, count):
                if count == linears_per_block:
                    return f'{name}_linear{start}'
                half = count // 2
                return (f'(checkLinearJoin (start := {start}) (first := {half}) (second := {half})\n'
                        f'      {join_linears(start, half)} {join_linears(start + half, half)})')

            yield (f'private theorem {name}_checked :\n'
                   f'    checkCharts rowIndex {pivot} {name} 0 {linear_count} = true :=\n'
                   f'  {join_linears(0, linear_count)}\n')
        yield (f'private theorem geometry{pivot_number}_eq : geometries {pivot} =\n'
               f'    {" ++ ".join(geom_names)} := by decide +kernel\n')
        yield (f'private theorem pivot{pivot_number}_checked :\n'
               f'    checkCharts rowIndex {pivot} (geometries {pivot}) 0 (4 ^ List.length ({pivot} : List (Fin 4))) = true := by\n'
               f'  change checkCharts rowIndex {pivot} (geometries {pivot}) 0 {linear_count} = true\n'
               f'  rw [geometry{pivot_number}_eq]\n')
        checks = [f'{name}_checked' for name in geom_names]
        rules = ['checkCharts_append', *checks, 'Bool.and_self'] if len(checks) > 1 else checks
        yield f'  simp only [{", ".join(rules)}]\n'
    pivot_list = lean_list(map(lean_list, pivots_list))
    cases = ' | '.join(['rfl'] * len(pivots_list))
    yield ('private theorem atlas_checked : ∀ pivots ∈ pivotLists,\n'
           '    checkCharts rowIndex pivots (geometries pivots) 0 (4 ^ pivots.length) = true := by\n'
           f'  rw [show pivotLists = {pivot_list} by decide +kernel]\n'
           '  intro pivots hpivots\n'
           '  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpivots\n'
           f'  rcases hpivots with {cases}\n'
           + ''.join(f'  · exact pivot{index}_checked\n' for index in range(len(pivots_list))))


THEOREM = '''end O2M2

theorem O2M2.positive_x4_finite_branch_certificate  :
    let images := atlas4.map (branchQuotient (256 : F) (2 : Fin 4));
let entries := atlas4.zipWith (fun u q => (radixKey (projectiveNormalize q), radixKey (projectiveNormalize u))) images;
  (images.all (fun q => radixKey q != 0) = true) ∧
  ∃ rows : List (ℕ × ℕ), (∀ entry ∈ entries, entry ∈ rows) ∧
    rows.Pairwise (fun a b => a.1 ≤ b.1) ∧ rows.Nodup ∧
    (List.zipWith (fun a c => a.1 != c.1) rows (rows.drop 2)).all id = true := by
  exact assemble atlas4 rowIndex.rows (fun _ => checkAtlas atlas_checked)
    (scan_pairwise _ _ _ rowIndex_scan) (scan_window _ _ _ rowIndex_scan)'''


if __name__ == '__main__':
    rows = calculate()
    if sys.argv[1:] == ['--patch']:
        print('*** Begin Patch\n*** Update File: LeanWorkspace/Proofs/O2M2/Buckets2.lean\n@@\n-end O2M2')
        for sections in (emit_tree(rows), emit_atlas(), [THEOREM]):
            for section in sections:
                for line in section.split('\n'):
                    print('+' + line)
        print('*** End Patch')
    else:
        print(f'62480 charts, {len(rows)} distinct rows, maximum bucket size 2')
