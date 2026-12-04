from itertools import combinations, product
import argparse


def blocks(dim):
    for pivots in combinations(range(5), dim):
        free = [pos for pos in range(5) if pos not in pivots]
        for tails in product(*(range(1 << sum(pos > pivot for pos in free)) for pivot in pivots)):
            dirs = tuple((1 << pivot) | sum(((tail >> index) & 1) << pos
                           for index, pos in enumerate(pos for pos in free if pos > pivot))
                         for pivot, tail in zip(pivots, tails))
            chart = [0]
            for direction in dirs:
                chart += [word ^ direction for word in chart]
            yield pivots, dirs, chart, free


def parity(word):
    return word.bit_count() % 2


def inspect(dim, table):
    exceptional = []
    survivors = []
    blocks_count = 0
    total = 0
    proper = {1: (1, 3), 2: (1, 2, 3), 3: (1,), 4: (1,), 5: ()}
    pairs = list(combinations(range(dim), 2))
    for pivots, dirs, chart, free in blocks(dim):
        blocks_count += 1
        bases = [sum(((bits >> index) & 1) << pos for index, pos in enumerate(free))
                 for bits in range(1 << len(free))]
        masks = [[mask for mask in range(32) if all(parity(mask & direction) == ((target >> index) & 1)
                  for index, direction in enumerate(dirs))] for target in range(1 << dim)]
        packed = 0
        sign_labels = []
        for diag, cross in product(range(1 << dim), range(1 << len(pairs))):
            total += len(bases) * (1 << dim)
            terms = [(left, right) for idx, (left, right) in enumerate(pairs) if (cross >> idx) & 1]
            code = sum(1 << (right * (right + 1) // 2 + left) for left, right in terms)
            code += sum(((diag >> index) & 1) << (index * (index + 1) // 2 + index)
                        for index in range(dim))
            shifts = []
            unconditional = False
            for delta in range(1, 1 << dim):
                shift = chart[delta]
                weight = shift.bit_count()
                polar = diag & delta
                for left, right in terms:
                    polar ^= (((delta >> right) & 1) << left) ^ (((delta >> left) & 1) << right)
                for mask in masks[polar]:
                    pure_z = (mask & ~shift).bit_count()
                    if pure_z in proper[weight]:
                        unconditional = True
                        packed |= (32 * delta + mask) << (8 * code)
                        break
                    if pure_z == 0 and weight in (2, 4):
                        value = (diag & delta).bit_count() + 2 * sum((delta >> row) & (delta >> col) & 1
                                                                   for row, col in terms)
                        difference = (mask & shift).bit_count() - value
                        assert difference % 2 == 0
                        shifts.append((delta, (difference // 2) % 2, mask))
                if unconditional:
                    break
            if not unconditional:
                exceptional.append((dirs, diag, cross))
                if dim == 2:
                    sign_labels.append((code, [32 * delta + mask for delta, constant, mask in shifts]))
                for high, base in product(range(1 << dim), bases):
                    if not any(constant ^ parity(delta & high) ^ parity(mask & base)
                               for delta, constant, mask in shifts):
                        survivors.append((dirs, base, diag, cross, high))
        table[dirs[0] if dirs else 0].append((list(dirs), packed, sign_labels))
    return (dim, blocks_count, total, len(exceptional), len(survivors))


def render(table):
    print('private def blockTable : List (List Block) := [')
    for group_idx, group in enumerate(table):
        print('  [')
        for idx, (dirs, packed, exceptions) in enumerate(group):
            signs = ', '.join(f'({code}, {labels})' for code, labels in exceptions)
            print(f'    ({dirs}, {hex(packed)}, [{signs}])' + (',' if idx < len(group) - 1 else ''))
        print('  ]' + (',' if group_idx < len(table) - 1 else ''))
    print(']')


def render_low():
    print('private def lowTable : List ℕ := [')
    for base in range(32):
        packed = 0
        for angle in range(4):
            witnesses = []
            for at_base in (12, 19):
                flips = base ^ at_base
                for kind, anchor_phase in ((1, 0), (2, 3)):
                    first = (flips & base).bit_count() + (anchor_phase if at_base == 19 else 0)
                    second = (flips & (base ^ 31)).bit_count() + (anchor_phase if at_base == 12 else 0)
                    if (second - first) % 4 == angle:
                        witnesses.append(flips + 32 * kind + 128 * (-first % 4))
            packed |= witnesses[0] << (9 * angle)
        print(f'  {hex(packed)}' + (',' if base < 31 else ''))
    print(']')


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--lean', action='store_true')
    parser.add_argument('--lean-low', action='store_true')
    args = parser.parse_args()
    table = [[] for _ in range(32)]
    counts = [inspect(dim, table) for dim in range(4)]
    if args.lean:
        render(table)
    elif args.lean_low:
        render_low()
    else:
        for count in counts:
            print(*count)
