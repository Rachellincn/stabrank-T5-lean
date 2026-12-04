from itertools import combinations, product
from sys import argv


MODULUS = 65537
RADIX = MODULUS**16
POWERS = [MODULUS**index for index in range(16)]
ALPHABET = [1, 256, 65536, 65281]


def coefficients():
    def parity_ket(parity, index):
        weight = index.bit_count()
        return ALPHABET[weight // 2] if weight % 2 == parity else 0

    even, odd = ([
        (parity_ket(parity, 2 * index) + parity_ket(parity, (2 * index) ^ 15)) % MODULUS
        for index in range(16)
    ] for parity in range(2))
    determinant = (even[1] * odd[3] - even[3] * odd[1]) % MODULUS
    first = [(odd[3] * left - even[3] * right) % MODULUS for left, right in zip(even, odd)]
    second = [(even[1] * right - odd[1] * left) % MODULUS for left, right in zip(even, odd)]
    return determinant, first, second


def key(values):
    inverse = pow(next(value for value in values if value), -1, MODULUS)
    return sum(value * inverse % MODULUS * power for value, power in zip(values, POWERS))


def chart_rows():
    determinant, first, second = coefficients()
    for dim in range(5):
        for pivots in combinations(range(4), dim):
            mask = sum(1 << pivot for pivot in pivots)
            bases = [index for index in range(16) if not index & mask]
            pairs = list(combinations(range(dim), 2))
            for base in bases:
                for offsets in product(bases, repeat=dim):
                    directions = [offset | (1 << pivot) for offset, pivot in zip(offsets, pivots)]
                    vertices = []
                    for vertex in range(2**dim):
                        active = [coord for coord in range(dim) if vertex >> coord & 1]
                        index = base
                        for coord in active:
                            index ^= directions[coord]
                        cross_mask = sum(1 << (right * (right - 1) // 2 + left)
                                         for left, right in pairs if left in active and right in active)
                        vertices.append((index, active, cross_mask))
                    for linear in range(4**dim):
                        for cross in range(2**len(pairs)):
                            raw = [0] * 16
                            for index, active, cross_mask in vertices:
                                phase = sum(linear >> (2 * coord) & 3 for coord in active)
                                phase += 2 * (cross & cross_mask).bit_count()
                                raw[index] = ALPHABET[phase % 4]
                            quotient = [(determinant * value - left * raw[1] - right * raw[3]) % MODULUS
                                        for value, left, right in zip(raw, first, second)]
                            yield key(quotient), key(raw)


def lean_list(items):
    return '[' + ', '.join(map(str, items)) + ']'


def emit(ordered):
    def emit_small_tree(rows):
        if len(rows) <= 8:
            print('(.leaf [')
            print(',\n'.join(f'  {image * RADIX + raw}' for image, raw in rows))
            print('])', end='')
            return
        midpoint = len(rows) // 2
        print(f'(.branch {rows[midpoint - 1][0]}')
        emit_small_tree(rows[:midpoint])
        print()
        emit_small_tree(rows[midpoint:])
        print(')', end='')

    def emit_tree(rows, label):
        if len(rows) <= 1024:
            print(f'private def {label} : RowTree :=')
            emit_small_tree(rows)
            print(f'\n\nprivate theorem {label}_sorted : {label}.rows.IsChain KeyLT :=\n'
                  f'  ascending_chain (by decide +kernel : ascending {label}.rows = true)\n')
            return
        midpoint = len(rows) // 2
        left, right = label + 'L', label + 'R'
        emit_tree(rows[:midpoint], left)
        emit_tree(rows[midpoint:], right)
        split_key = rows[midpoint - 1][0]
        print(f'private def {label} : RowTree := .branch {split_key}\n  {left} {right}\n')
        print(f'private theorem {label}_sorted : {label}.rows.IsChain KeyLT :=\n'
              f'  join_chain {split_key} {left} {right}\n'
              f'    {left}_sorted {right}_sorted (by decide +kernel)\n')

    emit_tree(ordered, 'certificate')
    pivot_lists = [[coord for coord in range(4) if mask >> coord & 1] for mask in range(16)]
    print(f'private theorem atlasPivots_eq : atlasPivots = {lean_list(map(lean_list, pivot_lists))} := rfl\n')
    for mask, pivots in enumerate(pivot_lists):
        dim = len(pivots)
        num_layouts = 2**((4 - dim) * (dim + 1))
        num_crosses = 2**(dim * (dim - 1) // 2)
        num_lines = 4**dim
        per_block = min(num_lines, 1024 // (num_layouts * num_crosses))
        print(f'private def pivots{mask} : List (Fin 4) := {lean_list(pivots)}\n')
        print(f'private def plans{mask} : List Layout := smallLayouts pivots{mask}\n')

        def emit_check(start, count):
            label = f'checked{mask}_{start}_{count}'
            if count <= per_block:
                proof = 'by decide +kernel'
            else:
                left = count // 2
                left_check = emit_check(start, left)
                right_check = emit_check(start + left, count - left)
                proof = (f'checkRows_split_lines certificate pivots{mask} plans{mask} '
                         f'{start} {left} {count - left}\n    {left_check} {right_check}')
            print(f'private theorem {label} : checkRows certificate\n'
                  f'    (valuesOn pivots{mask} plans{mask} (List.range\' {start} {count})) = true :=\n'
                  f'  {proof}\n')
            return label

        print_check = emit_check(0, num_lines)
        print(f'private theorem checked{mask} : checkRows certificate\n'
              f'    (valuesOn pivots{mask} (smallLayouts pivots{mask}) (List.range (4 ^ pivots{mask}.length))) '
              f'= true := by\n'
              f'  rw [List.range_eq_range\']\n'
              f'  exact {print_check}\n')

    print('private theorem certificate_checked : ∀ pivots ∈ atlasPivots,\n'
          '    checkRows certificate (valuesOn pivots (smallLayouts pivots) '
          '(List.range (4 ^ pivots.length))) = true := by\n'
          '  rw [atlasPivots_eq]\n'
          '  simp only [List.forall_mem_cons]\n'
          '  exact ⟨' + ', '.join(f'checked{mask}' for mask in range(8)) + ',\n'
          '    ' + ', '.join(f'checked{mask}' for mask in range(8, 16)) + ',\n'
          '    fun _ h => nomatch h⟩\n')


if __name__ == "__main__":
    rows = list(chart_rows())
    ordered = sorted(set(rows))
    assert len(rows) == 62480
    assert len(ordered) == 36720
    assert all(left[0] < right[0] for left, right in zip(ordered, ordered[1:]))
    if argv[1:] == ['--lean']:
        emit(ordered)
    else:
        print(coefficients())
        print(len(rows), len(ordered))
