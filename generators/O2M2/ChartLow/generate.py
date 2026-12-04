from itertools import combinations, product


def rows(pivots, anchor):
    free = [pos for pos in range(5) if pos not in pivots]
    return [
        (1 << anchor) | sum(((code >> index) & 1) << pos for index, pos in enumerate(free))
        for code in range(1 << len(free))
    ]


def certificate(directions, matrix):
    dimension = len(directions)
    for delta, mask in product(range(1 << dimension), range(32)):
        shift = 0
        for index, direction in enumerate(directions):
            if (delta >> index) & 1:
                shift ^= direction
        weights = (shift.bit_count(), (mask & (31 ^ shift)).bit_count())
        if weights not in {(0, 4), (2, 2), (4, 0)}:
            continue
        if all(
            (mask & direction).bit_count() % 2 == (delta & coeffs).bit_count() % 2
            for direction, coeffs in zip(directions, matrix)
        ):
            return (delta << 5) | mask
    raise ValueError((directions, matrix))


def block(inputs):
    return "0x" + bytes(reversed(list(inputs))).hex()


def main():
    print("private def tableOne : ℕ → Bool → ℕ")
    for pivot, diag in product(range(5), range(2)):
        certificates = (certificate([row], [diag]) for row in rows([pivot], pivot))
        print(f"  | {pivot}, {str(bool(diag)).lower()} => {block(certificates)}")
    print("  | _, _ => 0\n")
    print("private def tableTwo : ℕ → ℕ → Bool → ℕ")
    for pivots, high in product(combinations(range(5), 2), range(2)):
        left, right = pivots
        certificates = (
            certificate([first, second], [diagonal | (cross << 1), cross | (high << 1)])
            for first, second, low in product(rows(pivots, left), rows(pivots, right), range(4))
            for diagonal, cross in [(low & 1, low >> 1)]
        )
        print(f"  | {left}, {right}, {str(bool(high)).lower()} =>\n    {block(certificates)}")
    print("  | _, _, _ => 0")


if __name__ == "__main__":
    assert certificate([], []) == 15
    main()
