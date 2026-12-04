"""Generate paths identifying secondary column planes under monomial Clifford maps."""
import runpy
from pathlib import Path

import numpy as np

branch = runpy.run_path("Scratch/O2M3/Branch5/generate.py")
orbit = runpy.run_path("Scratch/O2M3/Branch1/generate.py")
data = np.load("/tmp/o2m3-branch5-data.npz")
uncovered = np.array([sum(bool(int(w) >> (3 * k) & 7) for k in range(16)) > 2
                      for w in data["codes4"]])
chosen = []
while uncovered.any():
    index = int((data["fixed"] & uncovered).sum(axis=1).argmax())
    uncovered &= ~data["fixed"][index]
    chosen.append(index)
chosen.sort()
columns = [branch["branch"](data["cols"], *map(int, data["cuts"][i, :3]), 4) for i in chosen]
reps, lookup = orbit["measurement_orbits"](columns)
lines = []
for pair in columns:
    rep, path = lookup[orbit["basis_key"](pair)]
    moved = pair
    for g in path:
        moved = orbit["apply_gate"](moved, g)
    index = reps[rep]
    a, b = orbit["pivot_rows"](moved)
    det = int(moved[0,a]*moved[1,b]-moved[0,b]*moved[1,a]) % 65537
    coeffs = []
    for r in columns[index]:
        coeffs += [int(r[a]*moved[1,b]-r[b]*moved[1,a]) * pow(det,-1,65537) % 65537,
                   int(moved[0,a]*r[b]-moved[0,b]*r[a]) * pow(det,-1,65537) % 65537]
    packed = sum(x << (17 * i) for i, x in enumerate(coeffs))
    lines.append(f"  ⟨{index}, {path}, {packed}⟩")
Path("/tmp/branch5_orbits.lean").write_text(
    "private def orbitData : Array OrbitData := #[\n" + ",\n".join(lines) + "\n]\n")
Path("/tmp/branch5_reps.txt").write_text(" ".join(map(str, reps)))
