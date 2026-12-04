from itertools import combinations


def polar_rows(dim, polar):
    return [
        sum(
            ((polar >> (max(row, col) * (max(row, col) + 1) // 2 + min(row, col))) & 1)
            << col
            for col in range(dim)
        )
        for row in range(dim)
    ]


def candidates(pivots, free, code):
    dim = len(pivots)
    directions = [
        (1 << pivot)
        | sum(((code >> (dim * offset + index)) & 1) << coord for offset, coord in enumerate(free))
        for index, pivot in enumerate(pivots)
    ]
    for delta in range(1 << dim):
        shift = 0
        for index, direction in enumerate(directions):
            if (delta >> index) & 1:
                shift ^= direction
        shift_weight = shift.bit_count()
        if shift_weight not in (0, 2, 4):
            continue
        for mask in range(32):
            if (mask & (31 ^ shift)).bit_count() != 4 - shift_weight:
                continue
            target = sum(((mask & direction).bit_count() % 2) << index
                         for index, direction in enumerate(directions))
            yield delta, target, delta | (mask << dim)


def pack(rows, width):
    return [sum(row << (width * offset) for offset, row in enumerate(rows[start:start + 64]))
            for start in range(0, len(rows), 64)]


def emit(name, blocks):
    yield f"private def {name} (block : ℕ) : List ℕ :="
    yield "  match block with"
    for index, chunks in enumerate(blocks):
        yield f"  | {index} => ["
        for offset, chunk in enumerate(chunks):
            yield f"    {chunk:#x}" + ("," if offset + 1 < len(chunks) else "]")
    yield "  | _ => []"


def main():
    charts = list(combinations(range(5), 3))
    blocks_three = []
    for pivots in charts:
        free = tuple(coord for coord in range(5) if coord not in pivots)
        choices = [list(candidates(pivots, free, code)) for code in range(64)]
        rows = []
        for polar in range(64):
            matrix = polar_rows(3, polar)
            images = [sum(((row & delta).bit_count() % 2) << index
                          for index, row in enumerate(matrix)) for delta in range(8)]
            for chart_choices in choices:
                rows.append(next(packed for delta, target, packed in chart_choices
                                 if images[delta] == target))
        blocks_three.append(pack(rows, 8))

    blocks_five = []
    for high in range(8):
        rows = []
        for low in range(4096):
            polar = 4096 * high + low
            matrix = polar_rows(5, polar)
            missing = next(index for index, row in enumerate(matrix)
                           if (row & (31 ^ (1 << index))).bit_count() % 2 == 0)
            delta = 31 ^ (1 << missing)
            mask = sum(((row & delta).bit_count() % 2) << index
                       for index, row in enumerate(matrix))
            rows.append(delta | (mask << 5))
        blocks_five.append(pack(rows, 10))

    print("\n".join([*emit("certificateThree", blocks_three), "", *emit("certificateFive", blocks_five)]))


if __name__ == "__main__":
    main()
