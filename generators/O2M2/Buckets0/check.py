from collections import Counter
from itertools import combinations, product

prime = 65537
powers = [prime**index for index in range(16)]
imag = [pow(256, phase, prime) for phase in range(4)]


def target(parity, index):
    tail = index.bit_count()
    weight = tail + (1 - (index & 7).bit_count() % 2)
    return 2 * imag[weight // 2] % prime if weight % 2 == parity else 0


def key(values):
    inv = pow(next(value for value in values if value), -1, prime)
    return sum(value * inv % prime * power for value, power in zip(values, powers))


def calculate():
    even = [target(0, index) for index in range(16)]
    odd = [target(1, index) for index in range(16)]
    delta = -even[8] * odd[0] % prime
    atlas_count = 0
    rows = set()
    shapes = {}
    for dim in range(5):
        for pivots in combinations(range(4), dim):
            shapes[pivots] = []
            mask = sum(1 << position for position in pivots)
            bases = [value for value in range(16) if not value & mask]
            for base in bases:
                for dirs in product(*[[value ^ (1 << pivot) for value in bases]
                                      for pivot in pivots]):
                    coords = []
                    shape = [16] * 16
                    for bits in product(range(2), repeat=dim):
                        index = base
                        for direction, bit in zip(dirs, bits):
                            if bit:
                                index ^= direction
                        cross_mask = sum((bits[left] * bits[right]) << (right * (right - 1) // 2 + left)
                                         for right in range(dim) for left in range(right))
                        coords.append((index, bits, cross_mask))
                        shape[index] = sum(bit << pos for pos, bit in enumerate(bits))
                    shapes[pivots].append(shape)
                    for linear in product(range(4), repeat=dim):
                        for cross in range(1 << (dim * (dim - 1) // 2)):
                            raw = [0] * 16
                            for index, bits, cross_mask in coords:
                                phase = sum(coeff * bit for coeff, bit in zip(linear, bits))
                                raw[index] = imag[(phase + 2 * (cross & cross_mask).bit_count()) % 4]
                            projected = [(delta * value + raw[0] * even[8] * odd[index]
                                          + raw[8] * odd[0] * even[index]) % prime
                                         for index, value in enumerate(raw)]
                            atlas_count += 1
                            assert any(projected), (pivots, base, dirs, linear, cross)
                            rows.add((key(projected), key(raw)))
    assert atlas_count == 62480
    assert len(rows) == 36720
    assert max(Counter(row[0] for row in rows).values()) == 2
    return sorted(rows), shapes


def lean_list(values):
    return '[' + ', '.join(map(str, values)) + ']'


def row_literal(row):
    return f'({row[0]}, {row[1]})'


def tree_literal(block, indent='  '):
    if len(block) <= 12:
        literals = (row_literal(row) for row in block)
        return '.leaf [\n' + ',\n'.join(indent + '  ' + row for row in literals) + '\n' + indent + ']'
    half = len(block) // 2
    inner = indent + '  '
    return f'.branch {row_literal(block[half])}\n{inner}({tree_literal(block[:half], inner)})\n' \
        f'{inner}({tree_literal(block[half:], inner)})'


def top_tree(blocks, start=0):
    if len(blocks) == 1:
        return f'rowBlock{start}'
    half = len(blocks) // 2
    return f'(.branch {row_literal(blocks[half][0])} {top_tree(blocks[:half], start)} ' \
        f'{top_tree(blocks[half:], start + half)})'


def emit(rows, shapes):
    print('set_option maxHeartbeats 0\nset_option maxRecDepth 40000\n')
    blocks = [rows[start:start + 1024] for start in range(0, len(rows), 1024)]
    for number, block in enumerate(blocks):
        print(f'private def rowBlock{number} : RowTree :=\n  {tree_literal(block)}\n')
    print(f'private def rowTree : RowTree :=\n  {top_tree(blocks)}\n')
    for number, block in enumerate(blocks):
        print(f'private def rows{number} : List Row := rowBlock{number}.rows')
        print(f'private def last{number} : List Row := {lean_list(map(row_literal, block[-2:]))}')
        print(f'private theorem end{number} : lastTwo rows{number} = last{number} := by rfl')
        print(f'private theorem size{number} : 2 ≤ rows{number}.length := by decide +kernel')
        start = '' if number == 0 else f'last{number - 1} ++ '
        print(f'private theorem pass{number} : good ({start}rows{number}) = true := by decide +kernel\n')
    print('private def orderedRows : List Row :=\n  ' + ' ++ '.join(f'rows{i}' for i in range(len(blocks))) + '\n')
    print('private theorem rowTree_rows : rowTree.rows = orderedRows := by')
    print('  simp only [rowTree, RowTree.rows, orderedRows, List.append_assoc, ' +
          ', '.join(f'rows{i}' for i in range(len(blocks))) + ']\n')
    print('private theorem orderedRows_good : good orderedRows = true := by')
    print('  unfold orderedRows')
    print(f'  have endPrev0 : lastTwo rows0 = last0 := end0')
    print(f'  have passed0 : good rows0 = true := pass0')
    for number in range(1, len(blocks)):
        prev = ' ++ '.join(f'rows{i}' for i in range(number))
        print(f'  have passed{number} : good (({prev}) ++ rows{number}) = true :=\n'
              f'    good_append _ _ passed{number - 1} (endPrev{number - 1}.symm ▸ pass{number})')
        if number + 1 < len(blocks):
            print(f'  have endPrev{number} : lastTwo (({prev}) ++ rows{number}) = last{number} :=\n'
                  f'    (lastTwo_append _ _ size{number}).trans end{number}')
    print(f'  exact passed{len(blocks) - 1}\n')

    for number, (pivots, group) in enumerate(shapes.items()):
        dim = len(pivots)
        cross_count = 1 << (dim * (dim - 1) // 2)
        width = max(1, 256 // (len(group) * cross_count))
        linear_count = 4**dim
        print(f'private def shapeData{number} : List (List ℕ) := [')
        print(',\n'.join('  ' + lean_list(shape) for shape in group))
        print(']')
        print(f'private theorem shapes{number} : shapes {lean_list(pivots)} = shapeData{number} := by')
        print('  exact beq_iff_eq.mp (by decide +kernel)\n')
        for offset in range(0, linear_count, width):
            count = min(width, linear_count - offset)
            print(f'private theorem scan{number}_{offset} : scan rowTree {dim} shapeData{number} '
                  f'(List.range\' {offset} {count}) = true := by decide +kernel')
            if offset == 0:
                print(f'private theorem through{number}_{count} : scan rowTree {dim} shapeData{number} '
                      f'(List.range {count}) = true := by rw [List.range_eq_range\']; exact scan{number}_0')
            else:
                print(f'private theorem through{number}_{offset+count} : scan rowTree {dim} shapeData{number} '
                      f'(List.range {offset+count}) = true :=\n'
                      f'  scan_range_add (start := {offset}) (count := {count}) rfl '
                      f'through{number}_{offset} scan{number}_{offset}')
        print(f'private theorem fullScan{number} : scan rowTree ({lean_list(pivots)} : List (Fin 4)).length '
              f'(shapes {lean_list(pivots)}) (List.range (4 ^ ({lean_list(pivots)} : List (Fin 4)).length)) '
              f'= true := by\n  rw [shapes{number}]\n  exact through{number}_{linear_count}\n')

    cases = [[pos for pos in range(4) if mask & (1 << pos)] for mask in range(16)]
    print('private theorem fullScan (pivots : List (Fin 4)) (valid : pivots ∈ (List.finRange 4).sublists) :\n'
          '    scan rowTree pivots.length (shapes pivots) (List.range (4 ^ pivots.length)) = true := by')
    print('  have order : (List.finRange 4).sublists = ' + lean_list(map(lean_list, cases)) + ' := by decide +kernel')
    print('  rw [order] at valid\n  simp only [List.mem_cons, List.not_mem_nil, or_false] at valid')
    print('  rcases valid with ' + ' | '.join('rfl' for _ in cases))
    for pivot in cases:
        print(f'  · exact fullScan{list(shapes).index(tuple(pivot))}')

    print('''
end O2M2

open O2M2

theorem O2M2.z4_finite_branch_certificate  :
    let images := atlas4.map (branchQuotient (256 : F) (0 : Fin 4));
let entries := atlas4.zipWith (fun u q => (radixKey (projectiveNormalize q), radixKey (projectiveNormalize u))) images;
  (images.all (fun q => radixKey q != 0) = true) ∧
  ∃ rows : List (ℕ × ℕ), (∀ entry ∈ entries, entry ∈ rows) ∧
    rows.Pairwise (fun a b => a.1 ≤ b.1) ∧ rows.Nodup ∧
    (List.zipWith (fun a c => a.1 != c.1) rows (rows.drop 2)).all id = true := by
  dsimp only
  rw [zip_map_self]
  change (List.all _ _ = true) ∧ ∃ rows : List Row, (∀ row ∈ atlas4.map entry, row ∈ rows) ∧ _
  obtain ⟨nonzero, complete, sorted, distinct, window⟩ :=
    certificate_of_scan rowTree orderedRows rowTree_rows orderedRows_good fullScan
  exact ⟨nonzero, orderedRows, complete, sorted, distinct, window⟩''')


if __name__ == '__main__':
    emit(*calculate())
