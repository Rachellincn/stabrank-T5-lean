from itertools import combinations


def parity(word):
    return word.bit_count() % 2


def choose_shift(normal):
    for shift in range(1, 32):
        if parity(normal & shift):
            continue
        if normal.bit_count() % 2:
            if shift.bit_count() in (1, 4):
                return shift
        elif shift.bit_count() == 2 and normal & ~shift:
            return shift
    raise ValueError(normal)


def enumerate_block(normal):
    hole = normal.bit_length() - 1
    pivots = [index for index in range(5) if index != hole]
    embed = [sum(((word >> col) & 1) << pos for col, pos in enumerate(pivots))
             for word in range(16)]
    graph = [word | (parity(word & normal) << hole) for word in embed]
    supports = {tuple(sorted(word ^ (offset << hole) for word in graph)) for offset in range(2)}
    shift = choose_shift(normal)
    delta = graph.index(shift)
    allowed = {1: (1, 3), 2: (1, 2, 3), 4: (1,)}[shift.bit_count()]
    pairs = list(combinations(range(4), 2))
    high_phases = [tuple(2 * parity(high & word) for word in range(16)) for high in range(16)]
    rays = set()
    for diagonal in range(16):
        for cross in range(64):
            terms = [(1 << row) | (1 << col) for index, (row, col) in enumerate(pairs)
                     if (cross >> index) & 1]
            phase = tuple(((diagonal & word).bit_count() + 2 * sum(
                word & pair == pair for pair in terms)) % 4 for word in range(16))
            polar = sum(((phase[delta ^ (1 << col)] - phase[delta] - phase[1 << col]) % 4 // 2)
                        << col for col in range(4))
            candidates = (embed[polar], embed[polar] ^ normal)
            mask = next(word for word in candidates if (word & ~shift).bit_count() in allowed)
            assert all((phase[word ^ delta] - phase[delta] + 2 * parity(mask & graph[word])) % 4
                       == phase[word] for word in range(16))
            for high in high_phases:
                rays.add(tuple((low + bit) % 4 for low, bit in zip(phase, high)))
    return supports, len(supports) * len(rays)


if __name__ == '__main__':
    print([0] + [choose_shift(normal) for normal in range(1, 32)])
    seen_supports = set()
    total = 0
    for normal in range(1, 32):
        supports, count = enumerate_block(normal)
        assert seen_supports.isdisjoint(supports)
        seen_supports.update(supports)
        total += count
        print(normal, count, flush=True)
    assert len(seen_supports) == 62 and total == 1_015_808
    print(total)
