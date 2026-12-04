#!/usr/bin/env python3
"""Check the whole development module by module.

`lake build` is not used: on this deep import chain the build tool itself
overflows its thread stack. Each module is compiled with
`lake env lean --tstack=4194304` in dependency order (independent modules in
parallel), and finally `Check.lean` prints the axioms of the main theorem.

Usage:  python3 scripts/check.py [-j JOBS] [--dry-run]
Prerequisite (once):  lake exe cache get
"""
import argparse, os, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, "LeanWorkspace", "Proofs")
OUT = os.path.join(ROOT, ".lake", "build", "lib", "lean")
PARTS = ["O2", "O2M2", "O2M3", "O2M4"]
IMPORT = re.compile(r"^import\s+(LeanWorkspace\.Proofs\.\S+)", re.M)


def modules():
    mods = {}
    for part in PARTS:
        for f in sorted(os.listdir(os.path.join(SRC, part))):
            if f.endswith(".lean"):
                name = f"LeanWorkspace.Proofs.{part}.{f[:-5]}"
                text = open(os.path.join(SRC, part, f), encoding="utf-8").read()
                mods[name] = set(IMPORT.findall(text))
    return mods


def layers(mods):
    done, result = set(), []
    while len(done) < len(mods):
        layer = sorted(m for m in mods if m not in done and mods[m] <= done)
        if not layer:
            sys.exit("import cycle or missing module: " + ", ".join(sorted(set(mods) - done)))
        result.append(layer)
        done |= set(layer)
    return result


def compile_one(mod):
    rel = mod.replace(".", "/")
    os.makedirs(os.path.dirname(os.path.join(OUT, rel)), exist_ok=True)
    cmd = ('ulimit -s unlimited 2>/dev/null; exec lake env lean --tstack=4194304 '
           '-o "$1" -i "$2" "$3"')
    r = subprocess.run(["bash", "-c", cmd, "_", os.path.join(OUT, rel + ".olean"),
                        os.path.join(OUT, rel + ".ilean"), rel + ".lean"],
                       cwd=ROOT, capture_output=True, text=True)
    return mod, r.returncode, (r.stdout + r.stderr)[-3000:]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("-j", type=int, default=os.cpu_count() or 4)
    ap.add_argument("--dry-run", action="store_true")
    a = ap.parse_args()
    L = layers(modules())
    print(f"{sum(map(len, L))} modules in {len(L)} dependency layers")
    if a.dry_run:
        for i, layer in enumerate(L):
            print(i, " ".join(m.rsplit(".", 2)[-2] + "." + m.rsplit(".", 1)[-1] for m in layer))
        return
    for i, layer in enumerate(L):
        with ThreadPoolExecutor(max_workers=a.j) as ex:
            for mod, rc, log in ex.map(compile_one, layer):
                print(("ok   " if rc == 0 else "FAIL ") + mod, flush=True)
                if rc != 0:
                    print(log)
                    sys.exit(1)
    r = subprocess.run(["bash", "-c", "ulimit -s unlimited 2>/dev/null; "
                        "exec lake env lean --tstack=4194304 Check.lean"],
                       cwd=ROOT, capture_output=True, text=True)
    print(r.stdout + r.stderr)
    sys.exit(r.returncode)


if __name__ == "__main__":
    main()
