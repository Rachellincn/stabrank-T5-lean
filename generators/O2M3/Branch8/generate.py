"""Recompute the finite-field witnesses and update the generated blocks in Branch8.lean."""

from collections import defaultdict
from itertools import combinations, product
from pathlib import Path
import re

import numpy as np

PRIME = 65537
PHASES = np.array([1, 256, 65536, 65281], dtype=np.int64)


def charts(n):
    for dim in range(n + 1):
        for pivots in combinations(range(n), dim):
            outside = [x for x in range(1 << n) if all(not (x >> p & 1) for p in pivots)]
            for base in outside:
                for tails in product(outside, repeat=dim):
                    directions = tuple(tail | (1 << p) for p, tail in zip(pivots, tails))
                    yield dim, pivots, base, directions


def atlas(n):
    words = set()
    for dim, pivots, base, directions in charts(n):
        indices = np.arange(1 << dim, dtype=np.int64)
        support = np.zeros(1 << dim, dtype=np.int64) + base
        for pos, direction in enumerate(directions):
            support ^= (indices >> pos & 1) * direction
        phases = np.zeros((4 ** dim, 1 << dim), dtype=np.int64)
        for pos in range(dim):
            phases += (np.arange(len(phases))[:, None] >> (2 * pos) & 3) * (indices >> pos & 1)
        pairs = [(i, j) for j in range(dim) for i in range(j)]
        for cross in range(1 << len(pairs)):
            exponent = phases.copy()
            for pos, (i, j) in enumerate(pairs):
                if cross >> pos & 1:
                    exponent += 2 * ((indices >> i) & (indices >> j) & 1)
            codes = [sum(int(digit) << (3 * int(x)) for digit, x in zip(row, support))
                     for row in (exponent % 4 + 1)]
            words.update(codes)
    codes = sorted(words)
    digits = np.array([[word >> (3 * x) & 7 for x in range(1 << n)] for word in codes])
    return codes, np.r_[0, PHASES][digits]


def branch(array, shift, mask, phase, n):
    pivot = ((shift or mask) & -(shift or mask)).bit_length() - 1
    xs = [x for x in range(1 << n) if not (x >> pivot & 1)]
    if not shift:
        xs = [x | (((1 - phase // 2) ^ ((x & mask).bit_count() & 1)) << pivot) for x in xs]
    signs = PHASES[[(phase + 2 * (x & mask).bit_count()) % 4 for x in xs]]
    return (array[..., xs] - array[..., [x ^ shift for x in xs]] * signs) % PRIME


def quotient(cols, rays):
    a, b = next(((a, b) for a, b in combinations(range(cols.shape[1]), 2)
                 if (cols[0, a] * cols[1, b] - cols[0, b] * cols[1, a]) % PRIME), (None, None))
    if a is None:
        return None, None
    u, v = cols
    delta = (u[a] * v[b] - u[b] * v[a]) % PRIME
    q = (delta * rays - rays[:, a, None] * ((v[b] * u - u[b] * v) % PRIME)
         - rays[:, b, None] * ((u[a] * v - v[a] * u) % PRIME)) % PRIME
    return (a, b), q


def rank(rows):
    rows = np.array(rows, dtype=np.int64).copy()
    r = 0
    for i in range(rows.shape[1]):
        cand = np.flatnonzero(rows[r:, i])
        if len(cand):
            other = r + cand[0]
            rows[[r, other]] = rows[[other, r]]
            rows[r] = rows[r] * pow(int(rows[r, i]), -1, PRIME) % PRIME
            rows[r+1:] = (rows[r+1:] - rows[r+1:, i, None] * rows[r]) % PRIME
            r += 1
    return r


def normalize(rows):
    leads = rows[np.arange(len(rows)), (rows != 0).argmax(axis=1)]
    inverses = np.array([pow(int(a), -1, PRIME) if a else 0 for a in leads])
    return rows * inverses[:, None] % PRIME


def find_cuts(cols, rays):
    cuts = []
    for shift, mask in product(range(16), repeat=2):
        if shift == mask == 0:
            continue
        for phase in range((shift & mask).bit_count() % 2, 4, 2):
            reduced = branch(cols, shift, mask, phase, 4)
            pivots, quot = quotient(reduced, rays)
            if pivots is None:
                continue
            groups = defaultdict(list)
            for i, key in enumerate(map(tuple, normalize(quot))):
                groups[key].append(i)
            zeros = groups.pop((0,) * 8, [])
            if len(zeros) >= 2 and rank(rays[zeros]) >= 2:
                continue
            if any(len(group) + len(zeros) >= 3 and rank(rays[group + zeros]) >= 3
                   for group in groups.values()):
                continue
            cut = (shift, mask, phase, *pivots)
            cuts.append(cut)
    return cuts


def pack(values, width):
    return sum(int(value) << (width * index) for index, value in enumerate(values))


def chunks(values, width, size):
    return [hex(pack(values[i:i + size], width)) for i in range(0, len(values), size)]


def choose_cuts(fixed):
    remaining = fixed.any(axis=0)
    chosen = []
    while remaining.any():
        best = int((fixed & remaining).sum(axis=1).argmax())
        chosen.append(best)
        remaining &= ~fixed[best]
    return sorted(chosen)


def choose_moments(columns, rays, canonical, pivots, rng):
    # Compose the determinant-scaled quotient with two linear forms.
    u, v = columns
    a, b = pivots
    determinant = (u[a] * v[b] - u[b] * v[a]) % PRIME
    _, projected = quotient(columns, rays)
    zeros = ~projected.any(axis=1)
    for _ in range(2000):
        trial = rng.integers(0, PRIME, size=(8, 2))
        weights = determinant * trial
        weights[a] -= (v[b] * u - u[b] * v) @ trial
        weights[b] -= (u[a] * v - v[a] * u) @ trial
        weights %= PRIME
        assert not (columns @ weights % PRIME).any()
        values = rays @ weights % PRIME
        if not np.array_equal(~values.any(axis=1), zeros):
            continue
        groups = defaultdict(list)
        for i, key in zip(canonical, map(tuple, normalize(values[canonical]))):
            groups[key].append(i)
        base = groups.pop((0, 0), [])
        if all(len(group) + len(base) <= 2 or rank(rays[base + group]) <= 2
               for group in groups.values()):
            return weights, values
    raise RuntimeError(f"Could not find linear forms for {columns.tolist()}")


def generate_measurements(cuts, columns, rays):
    canonical = np.unique(normalize(rays), axis=0, return_index=True)[1]
    rng = np.random.default_rng(12342)
    measurements = []
    fibers = []
    for shift, mask, phase, a, b in cuts:
        weights, values = choose_moments(
            branch(columns, shift, mask, phase, 4), rays, canonical, (a, b), rng
        )
        support = shift or mask
        pivot = (support & -support).bit_length() - 1
        tail = 0 if shift else (mask % (1 << pivot)) | ((mask >> (pivot + 1)) << pivot)
        offset = 0 if shift else 1 - phase // 2
        measurements.append(
            f"  ⟨{shift}, {mask}, {phase}, {pivot}, {tail}, {offset}, {a}, {b}, "
            f"{hex(pack(weights[:, 0], 17))}, {hex(pack(weights[:, 1], 17))}⟩"
        )
        keys = [
            int(y) * pow(int(x), -1, PRIME) % PRIME + 2 if x else int(bool(y))
            for x, y in values
        ]
        entries = [k * 2048 + j for k, j in sorted((key, i) for i, key in enumerate(keys))]
        fibers.append(chunks(entries, 28, 24))
    return measurements, fibers


def chart_witnesses(witness_by_word):
    for dimension, _, base, directions in charts(4):
        if dimension < 2:
            continue
        coordinates = [16] * 16
        for active in range(1 << dimension):
            point = base
            for j, direction in enumerate(directions):
                if active >> j & 1:
                    point ^= direction
            coordinates[point] = active
        pairs = [(j, k) for k in range(dimension) for j in range(k)]
        witnesses = []
        for linear, cross in product(range(4 ** dimension), range(2 ** len(pairs))):
            digits = []
            for active in coordinates:
                if active == 16:
                    digits.append(0)
                    continue
                exponent = sum((linear >> (2 * j)) & 3 for j in range(dimension) if active >> j & 1)
                exponent += 2 * sum((cross >> p) & 1 for p, (j, k) in enumerate(pairs)
                                    if (active >> j) & (active >> k) & 1)
                digits.append(exponent % 4 + 1)
            witnesses.append(witness_by_word[pack(digits, 3)])
        packed = ', '.join(chunks(witnesses, 7, 32))
        yield f"  ⟨{dimension}, {coordinates}, {hex(pack(coordinates, 5))}, #[{packed}]⟩"


def emit_measurements(measurements, chart_rows, cuts):
    lines = ["private def measurements : List Measurement := [", ",\n".join(measurements), "]", ""]
    paulis = [
        pack([((phase + 2 * (mask & x).bit_count()) % 4) * 16 + (x ^ shift)
              for x in range(16)], 6)
        for shift, mask, phase, *_ in cuts
    ]
    lines.append(f"private def packedPaulis : ℕ := {hex(pack(paulis, 96))}")
    lines.append("")
    parts = []
    ordinary_rows, full_chart = chart_rows[:-1], chart_rows[-1]
    for start in range(0, len(ordinary_rows), 20):
        part = f"chartsPart{len(parts)}"
        parts.append(part)
        lines.extend([f"private def {part} : List Chart := [",
                      ",\n".join(ordinary_rows[start:start + 20]), "]", ""])
    lines.extend(["private def fullChart : Chart :=", full_chart, ""])
    lines.extend(["private def fullChartList : List Chart := [fullChart]", ""])
    parts.append("fullChartList")
    lines.append("private def charts : List Chart := " + " ++ ".join(parts))
    return "\n".join(lines), parts


def emit_fibers(fibers):
    definitions = [
        f"private def fiberData{i} : List ℕ := [\n  " + ",\n  ".join(data) + "\n]"
        for i, data in enumerate(fibers)
    ]
    definitions.append(
        "private def fiberData : Array (List ℕ) := #[\n  "
        + ", ".join(f"fiberData{i}" for i in range(len(fibers))) + "\n]"
    )
    return "\n\n".join(definitions)


def emit_fiber_checks(count):
    checks = [
        f"private theorem verifiedFiber{i} : checkMeasurementIndex {i} = true := by decide +kernel"
        for i in range(count)
    ]
    dispatch = [
        "private theorem fiberChecked (i : ℕ) (hi : i < measurements.length) :",
        "    checkMeasurementIndex i = true := by",
        f"  change i < {count} at hi",
        "  interval_cases i",
        *(f"  · exact verifiedFiber{i}" for i in range(count)),
    ]
    return "\n".join(checks + [""] + dispatch)


def emit_chart_checks(parts):
    checks = [
        f"private theorem verifiedCharts{i} : {part}.all checkChartRow = true := by decide +kernel"
        for i, part in enumerate(parts[:-1])
    ]
    full_checks = [
        f"private theorem fullBlock{i} : fullChart.checkRange {8 * i} 8 = true := by decide +kernel"
        for i in range(32)
    ]
    return "\n".join(checks + [""] + full_checks + [
        "",
        "private theorem fullBlock (i : ℕ) (hi : i < 32) :",
        "    fullChart.checkRange (8 * i) 8 = true := by",
        "  interval_cases i",
        *(f"  · exact fullBlock{i}" for i in range(32)),
        "",
        "private theorem fullChartChecked : fullChartList.all checkChartRow = true := by",
        "  have hc : fullChart.checkCoordinates = true := by decide +kernel",
        "  simp only [fullChartList, List.all_cons, List.all_nil, Bool.and_true, checkChartRow,",
        "    ite_eq_left (show fullChart.dim = 4 by rfl), hc, Bool.true_and]",
        "  exact List.all_eq_true.mpr fun i hi => fullBlock i (List.mem_range.mp hi)",
        "",
        "private theorem allAppend {α : Type*} {p : α → Bool} {xs ys : List α}",
        "    (hx : xs.all p = true) (hy : ys.all p = true) : (xs ++ ys).all p = true :=",
        "  List.all_append.trans (Bool.and_eq_true_iff.mpr ⟨hx, hy⟩)",
        "",
        "private theorem chartPartsChecked : charts.all checkChartRow = true := by",
        "  have h0 := verifiedCharts0",
        *(f"  have h{i} := allAppend h{i - 1} verifiedCharts{i}" for i in range(1, len(parts) - 1)),
        f"  exact allAppend h{len(parts) - 2} fullChartChecked",
    ])


def main():
    seed_columns = np.array([
        [int(PHASES[x.bit_count() // 2]) if x.bit_count() % 2 == b else 0 for x in range(32)]
        for b in range(2)
    ], dtype=np.int64)
    columns = branch(seed_columns, 15, 16, 0, 5)
    codes3, rays3 = atlas(3)
    codes4, rays4 = atlas(4)
    all_cuts = find_cuts(columns, rays3)
    coords = np.arange(16)
    fixed = np.array([
        np.all(rays4 == rays4[:, coords ^ shift] * PHASES[
            [(phase + 2 * (int(x) & mask).bit_count()) % 4 for x in coords]
        ] % PRIME, axis=1)
        for shift, mask, phase, *_ in all_cuts
    ])
    chosen = choose_cuts(fixed)
    live = ~fixed.any(axis=0)
    survivors = len(np.unique(normalize(rays4[live]), axis=0))
    assert (len(all_cuts), survivors) == (418, 33)
    assert np.all(np.count_nonzero(rays4[live], axis=1) <= 2)
    assert np.array_equal(live, ~fixed[chosen].any(axis=0))
    assert len(chosen) == 97 and len(codes3) == 1221
    print(f"{len(all_cuts)} exclusions, {len(chosen)} selected, {survivors} projective survivors", flush=True)
    fixed_selected = fixed[chosen]
    witness_by_word = dict(zip(codes4, fixed_selected.argmax(axis=0)))
    selected_cuts = [all_cuts[i] for i in chosen]
    measurements, fibers = generate_measurements(selected_cuts, columns, rays3)
    chart_rows = list(chart_witnesses(witness_by_word))
    measurements_text, parts = emit_measurements(measurements, chart_rows, selected_cuts)
    atlas_text = f"private def packedAtlas : ℕ := {hex(pack(codes3, 24))}"
    blocks = {
        "measurements": measurements_text,
        "atlas": atlas_text,
        "fibers": emit_fibers(fibers),
        "fiber checks": emit_fiber_checks(len(chosen)),
        "chart checks": emit_chart_checks(parts),
    }
    proof = Path(__file__).resolve().parents[3] / "LeanWorkspace/Proofs/O2M3/Branch8.lean"
    source = proof.read_text()
    for label, body in blocks.items():
        begin, end = f"-- BEGIN GENERATED {label}", f"-- END GENERATED {label}"
        source, count = re.subn(f"{begin}\n.*?{end}", lambda _: f"{begin}\n{body}\n{end}", source, flags=re.S)
        assert count == 1
    proof.write_text(source)


if __name__ == "__main__":
    main()
