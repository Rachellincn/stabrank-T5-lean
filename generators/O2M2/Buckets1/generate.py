import argparse
from collections import Counter, defaultdict
from itertools import combinations, product
from pathlib import Path
import subprocess

MOD = 65537
IMAG = 256
PHASES = [pow(IMAG, exponent, MOD) for exponent in range(4)]
RADICES = [MOD**index for index in range(16)]
RADIX = MOD**16


def atlas_charts():
    for dim in range(5):
        for pivots in combinations(range(4), dim):
            mask = sum(1 << pivot for pivot in pivots)
            choices = [point for point in range(16) if point & mask == 0]
            dirs = sorted(
                (sum(direction << (4 * index) for index, direction in enumerate(directions)),
                 directions)
                for directions in product(
                    *[[choice | (1 << pivot) for choice in choices] for pivot in pivots])
            )
            for base in choices:
                for code, directions in dirs:
                    yield pivots, base, code, directions


def ket_entries(pivots, base, directions):
    dim = len(pivots)
    support = []
    for coordinate in range(1 << dim):
        indices = [index for index in range(dim) if coordinate >> index & 1]
        point = base
        for index in indices:
            point ^= directions[index]
        cross_mask = sum(1 << (right * (right - 1) // 2 + left)
                         for left, right in combinations(indices, 2))
        support.append((point, indices, cross_mask))
    for linear in range(4**dim):
        linear_phase = [sum((linear >> (2 * index)) & 3 for index in indices)
                        for _, indices, _ in support]
        for cross in range(2**(dim * (dim - 1) // 2)):
            values = [0] * 16
            for (point, _, cross_mask), phase in zip(support, linear_phase):
                values[point] = PHASES[(phase + 2 * (cross & cross_mask).bit_count()) % 4]
            yield values


def parity(point, kind):
    weight = point.bit_count()
    return PHASES[weight // 2] if weight % 2 == kind else 0


COLS = [[(parity(point << 1, kind) - (-1)**((point & 6).bit_count()) *
          parity((point << 1) ^ 3, kind)) % MOD for point in range(16)]
        for kind in range(2)]
DET = (COLS[0][0] * COLS[1][2] - COLS[0][2] * COLS[1][0]) % MOD
LEFT = [(COLS[1][2] * even - COLS[0][2] * odd) % MOD for even, odd in zip(*COLS)]
RIGHT = [(COLS[0][0] * odd - COLS[1][0] * even) % MOD for even, odd in zip(*COLS)]


def quotient(values):
    return [(DET * value - left * values[0] - right * values[2]) % MOD
            for value, left, right in zip(values, LEFT, RIGHT)]


def normalized_key(values):
    pivot = next((value for value in values if value), 0)
    inv = pow(pivot, MOD - 2, MOD)
    return sum((value * inv % MOD) * radix for value, radix in zip(values, RADICES))


def plan_bits(pivots, base, directions):
    packed = 0
    for coordinate in range(1 << len(pivots)):
        point = base
        for index, direction in enumerate(directions):
            if coordinate >> index & 1:
                point ^= direction
        packed |= (coordinate + 1) << (5 * point)
    return packed


def join(proofs, lemma):
    if len(proofs) == 1:
        return proofs[0]
    middle = len(proofs) // 2
    return f'({lemma} {join(proofs[:middle], lemma)} {join(proofs[middle:], lemma)})'


def phase_tables(dim):
    for coord in range(16):
        indices = [index for index in range(dim) if coord >> index & 1]
        lin = sum((sum((code >> (2 * index)) & 3 for index in indices) % 4) << (2 * code)
                  for code in range(4**dim))
        cross_mask = sum(1 << (right * (right - 1) // 2 + left)
                         for left, right in combinations(indices, 2))
        quad = sum((2 * ((code & cross_mask).bit_count() % 2)) << (2 * code)
                   for code in range(2**(dim * (dim - 1) // 2)))
        yield f'({lin:#x}, {quad:#x})'


def emit(rows, families):
    output = []
    append = output.append
    page_count = 64
    for dim in range(5):
        append(f'private def phaseTable{dim} : PhaseTable := [\n  ' + ',\n  '.join(phase_tables(dim)) + ']')
        append(f'private theorem phaseTable{dim}_checked : checkTable {dim} phaseTable{dim} :=\n'
               f'  checkedTableHalves (by decide +kernel) (by decide +kernel)')

    def tree(start, stop, lower, upper):
        name = f'rowTree{start}_{stop}'
        if stop - start == 1:
            page = rows[start * page_count:stop * page_count]
            packed = sum(((first << 257) | second) << (514 * index)
                         for index, (first, second) in enumerate(page))
            append(f'private def {name}_data : ℕ := {packed:#x}')
            append(f'private def {name} : RowTree := .page {len(page)} {name}_data')
            append(f'private theorem {name}_ordered : OrderedRows {lower} {upper} {name} :=\n'
                   f'  checkedPage (count := {len(page)}) (packed := {name}_data) (by decide +kernel)')
        else:
            middle = (start + stop) // 2
            split = rows[middle * page_count][0]
            left = tree(start, middle, lower, split)
            right = tree(middle, stop, split, upper)
            append(f'private def {name} : RowTree := .fork {split} {left} {right}')
            append(f'private theorem {name}_ordered : OrderedRows {lower} {upper} {name} :=\n'
                   f'  orderedFork {left}_ordered {right}_ordered (by decide)')
        return name

    root = tree(0, (len(rows) + page_count - 1) // page_count, 0, RADIX)
    append(f'private abbrev certificateTree := {root}')
    append(f'private theorem certificateOrder : OrderedRows 0 {RADIX} certificateTree := {root}_ordered')
    pivot_names = []
    family_proofs = []
    limit = 128
    for mask in range(16):
        pivots = tuple(index for index in range(4) if mask >> index & 1)
        charts = families[pivots]
        dim = len(pivots)
        total_phases = 4**dim * 2**(dim * (dim - 1) // 2)
        pv = f'pivots{mask}'
        codes = f'dirCodes{mask}'
        pivot_names.append(pv)
        append(f'private def {pv} : List (Fin 4) := {list(pivots)}')
        append(f'private def {codes} : List ℕ := {sorted({code for _, code, _ in charts})}')
        dir_proofs = []
        for start in range(0, 16**dim, 1024):
            count = min(1024, 16**dim - start)
            proof = f'dirCheck{mask}_{start}'
            dir_proofs.append(proof)
            append(f'private theorem {proof} : DirsOK {pv} {codes} {start} {start + count} :=\n'
                   f'  checkedDirs (start := {start}) (count := {count}) (by decide +kernel)')

        block_names = []
        phase_proofs = []
        group_size = max(1, limit // total_phases)
        for offset in range(0, len(charts), group_size):
            block = charts[offset:offset + group_size]
            name = f'charts{mask}_{offset}'
            block_names.append(name)
            append(f'private def {name} : List Chart := [\n  ' + ',\n  '.join(
                f'({base}, {code}, {plan:#x})' for base, code, plan in block) + ']')
            proofs = []
            for start in range(0, total_phases, limit):
                count = min(limit, total_phases - start)
                proof = f'phaseCheck{mask}_{offset}_{start}'
                proofs.append(proof)
                append(f'private theorem {proof} : PhaseOK certificateTree {dim} phaseTable{dim} {name} {start} {start + count} :=\n'
                       f'  checkedBlock (start := {start}) (count := {count}) (by decide +kernel)')
            phase_proofs.append(join(proofs, 'phaseJoin'))
        family = f'family{mask}'
        family_proofs.append(family)
        append(f'private theorem {family} : FamilyOK certificateTree {pv} :=\n'
               f'  checkedFamily (codes := {codes}) (charts := {join(block_names, "List.append")})\n'
               f'    phaseTable{dim}_checked {join(dir_proofs, "dirsJoin")} rfl (by decide +kernel)\n'
               f'    {join(phase_proofs, "phaseAppend")}')

    expression = '(fun _ mem => False.elim (List.not_mem_nil mem))'
    for proof in reversed(family_proofs):
        expression = f'(familyCons {proof}\n    {expression})'
    append('private theorem allFamilies : ∀ pivots ∈ (List.finRange 4).sublists,\n'
           '    FamilyOK certificateTree pivots := by\n'
           f'  change ∀ pivots ∈ [{", ".join(pivot_names)}], FamilyOK certificateTree pivots\n'
           f'  exact {expression}')
    return output


FINAL = '''end O2M2

open O2M2 in
theorem O2M2.x2z2_finite_branch_certificate  :
    let images := atlas4.map (branchQuotient (256 : F) (1 : Fin 4));
let entries := atlas4.zipWith (fun u q => (radixKey (projectiveNormalize q), radixKey (projectiveNormalize u))) images;
  (images.all (fun q => radixKey q != 0) = true) ∧
  ∃ rows : List (ℕ × ℕ), (∀ entry ∈ entries, entry ∈ rows) ∧
    rows.Pairwise (fun a b => a.1 ≤ b.1) ∧ rows.Nodup ∧
    (List.zipWith (fun a c => a.1 != c.1) rows (rows.drop 2)).all id = true := by
  let quot := branchQuotient (256 : F) (1 : Fin 4)
  let entry (ket : Ket F 4) :=
    (radixKey (projectiveNormalize (quot ket)), radixKey (projectiveNormalize ket))
  have covered (ket : Ket F 4) (mem : ket ∈ atlas4) :
      (radixKey (quot ket) != 0) = true ∧ entry ket ∈ treeRows certificateTree := by
    obtain ⟨pivots, hp, base, hb, code, hc, gb, gd, linear, hl, cross, hx, rfl⟩ := atlas_chart mem
    exact allFamilies pivots hp base hb code hc gb gd linear hl cross hx
  have ordered := certificateOrder.1
  dsimp only
  refine ⟨List.all_eq_true.mpr ?_, treeRows certificateTree, ?_, ?_, ?_, strictRows_window ordered⟩
  · intro image mem
    obtain ⟨ket, hm, rfl⟩ := List.mem_map.mp mem
    exact (covered ket hm).1
  · rw [List.zipWith_map_right, List.zipWith_self]
    intro row mem
    obtain ⟨ket, hm, rfl⟩ := List.mem_map.mp mem
    exact (covered ket hm).2
  · exact ordered.imp (fun strict => Nat.le_of_lt strict)
  · exact List.nodup_iff_pairwise_ne.mpr (ordered.imp (fun strict eq => (Nat.ne_of_lt strict) (congrArg Prod.fst eq)))
'''


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--apply', action='store_true')
    args = parser.parse_args()
    charts = list(atlas_charts())
    entries = []
    zeros = []
    families = defaultdict(list)
    for pivots, base, code, directions in charts:
        families[pivots].append((base, code, plan_bits(pivots, base, directions)))
        for phase, values in enumerate(ket_entries(pivots, base, directions)):
            quot = quotient(values)
            if not any(quot):
                zeros.append((pivots, base, code, phase))
            entries.append((normalized_key(quot), normalized_key(values)))
    rows = sorted(set(entries))
    buckets = Counter(first for first, _ in rows)
    print('charts/entries/rows/zeros/max bucket:', len(charts), len(entries), len(rows),
          len(zeros), max(buckets.values()))
    if args.apply:
        generated = '\n\n'.join(emit(rows, families)) + '\n\n' + FINAL
        path = Path('LeanWorkspace/Proofs/O2M2/Buckets1.lean')
        current = path.read_text()
        if not current.endswith(generated):
            if not current.endswith('\nend O2M2\n'):
                raise SystemExit('Expected the ungenerated Lean scaffold')
            patch = (f'*** Begin Patch\n*** Update File: {path}\n@@\n-end O2M2\n'
                     + ''.join('+' + line + '\n' for line in generated.splitlines())
                     + '*** End Patch\n')
            subprocess.run(['apply_patch'], input=patch, text=True, check=True)
