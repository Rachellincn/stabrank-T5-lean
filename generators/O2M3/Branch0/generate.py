"""Regenerate the packed certificates in Branch0.lean.

Run with the project Python environment and pass `emit PATH` to replace
the generated data in a Lean file, or `emit` to print it.
"""

from itertools import combinations, product
from collections import Counter
from pathlib import Path
import sys

import numpy as np

P = 65537
I = np.array([1, 256, 65536, 65281], dtype=np.int64)

def parity(x):
    return x.bit_count() % 2

def atlas(n):
    result = []
    for d in range(n + 1):
        for pivots in combinations(range(n), d):
            other = [j for j in range(n) if j not in pivots]
            free = [sum(b << j for b, j in zip(bs, other)) for bs in product(range(2), repeat=len(other))]
            for base in free:
                for cols in product(free, repeat=d):
                    # Require reduced row echelon form to enumerate each support once.
                    if any(v % (1 << j) for v, j in zip(cols, pivots)):
                        continue
                    dirs = [v | (1 << j) for v, j in zip(cols, pivots)]
                    support = [base ^ xor(v for j, v in enumerate(dirs) if t >> j & 1) for t in range(1 << d)]
                    for linear in product(range(4), repeat=d):
                        for cross in product(range(2), repeat=d*(d-1)//2):
                            row = np.zeros(1 << n, dtype=np.int64)
                            for t, x in enumerate(support):
                                e = sum(v for j, v in enumerate(linear) if t >> j & 1)
                                e += 2*sum(v for (j,k),v in zip(combinations(range(d),2), cross) if t >> j & 1 and t >> k & 1)
                                row[x] = I[e % 4]
                            result.append(row)
    return np.array(result)

def xor(xs):
    z = 0
    for x in xs:
        z ^= x
    return z

def branch(cols, n, shift, mask, phase, pivot=None, tail=None, offset=None):
    if pivot is None:
        v = shift or mask or 1
        pivot = (v & -v).bit_length()-1
    if tail is None:
        tail = 0 if shift else (mask % (1 << pivot)) | ((mask >> (pivot+1)) << pivot)
    if offset is None:
        offset = 0 if shift else (1 + phase//2)%2
    xs = [((x >> pivot) << (pivot+1)) | (x % (1 << pivot)) | ((offset ^ parity(x & tail)) << pivot)
          for x in range(1 << (n-1))]
    return (cols[xs] - I[(phase + 2*np.array([parity(x & mask) for x in xs])) % 4,None] * cols[[x ^ shift for x in xs]]) % P

def pivots(c):
    return next(((x,y) for x,y in combinations(range(len(c)),2)
                  if (int(c[x,0])*int(c[y,1])-int(c[x,1])*int(c[y,0]))%P), None)

def quotient(c, rays, rows):
    x,y = rows
    a,b = c[x]
    d,e = c[y]
    return ((a*e-b*d)*rays - (e*c[:,0]-d*c[:,1])*rays[:,x,None] - (a*c[:,1]-b*c[:,0])*rays[:,y,None]) % P

INV = np.array([0] + [pow(x,-1,P) for x in range(1,P)], dtype=np.int64)

def normalize(rays):
    lead = (rays != 0).argmax(axis=1)
    return rays*INV[rays[np.arange(len(rays)),lead],None] % P

def encode(ray):
    digits = {0:0, 1:1, 256:2, 65536:3, 65281:4}
    return sum(digits[x] << (3*j) for j,x in enumerate(ray))

def select_cuts():
    orig = np.array([[I[(x.bit_count()//2)%4] if parity(x)==b else 0 for b in range(2)] for x in range(32)])
    cols = branch(orig,5,1,2,0)
    a3,a4 = atlas(3),atlas(4)
    good = []
    for shift, mask in product(range(16), repeat=2):
        if shift == mask == 0:
            continue
        for phase in range(parity(shift & mask), 4, 2):
            c = branch(cols,4,shift,mask,phase)
            rows = pivots(c)
            if rows is None:
                continue
            q = normalize(quotient(c,a3,rows))
            if np.any(~q.any(axis=1)):
                continue
            fibers = Counter(map(tuple,q))
            if max(fibers.values()) <= 2:
                good.append((shift,mask,phase,*rows))
    coverage = {}
    for cut in good:
        s,m,e,*_ = cut
        sign = I[(e+2*np.array([parity(x&m) for x in range(16)]))%4]
        fixed = (a4[:,[x^s for x in range(16)]]*sign%P == a4).all(axis=1)
        coverage[cut] = fixed
    remaining = np.ones(len(a4),dtype=bool)
    for fixed in coverage.values():
        remaining &= ~fixed
    target = ~remaining
    chosen = []
    while target.any():
        cut = max(good,key=lambda cut: (coverage[cut]&target).sum())
        chosen.append(cut)
        target &= ~coverage[cut]
    assert len(chosen) == 91
    assert len(a3) == 1080
    assert remaining.sum() == 32
    assert np.all(np.count_nonzero(a4[remaining], axis=1) == 2)
    return cols, chosen, a3, a4, coverage


def charts(n, pivot_mask):
    pivots = [j for j in range(n) if pivot_mask >> j & 1]
    allowed = [x for x in range(1 << n) if x & pivot_mask == 0]
    d = len(pivots)
    for base in allowed:
        for words in product(allowed, repeat=d):
            dirs = [word | 1 << pos for word, pos in zip(words, pivots)]
            yield d, [base ^ xor(v for j, v in enumerate(dirs) if t >> j & 1)
                      for t in range(1 << d)]

def chart_code(d, points, linear, cross):
    pairs = [(j,k) for k in range(d) for j in range(k)]
    exponents = [
        (sum((linear >> (2*j) & 3) for j in range(d) if t >> j & 1)
         + 2*sum((cross >> i & 1) for i,(j,k) in enumerate(pairs)
                 if (t >> j & 1) and (t >> k & 1))) % 4
        for t in range(1 << d)
    ]
    offset = exponents[points.index(min(points))]
    return sum((1+(e-offset)%4) << (3*x) for x,e in zip(points,exponents))

def emit(path):
    cols, chosen, a3, a4, coverage = select_cuts()
    data = []
    cut_data = []
    for s,m,e,x,y in chosen:
        word = s or m
        p = (word & -word).bit_length()-1
        tail = 0 if s else (m % (1 << p)) | ((m >> (p+1)) << p)
        offset = 0 if s else (1 + e//2)%2
        c = branch(cols, 4, s, m, e)
        a,b = map(int,c[x])
        g,h = map(int,c[y])
        delta = (a*h-b*g)%P
        left = sum(int(v) << (17*j) for j,v in enumerate((h*c[:,0]-g*c[:,1])%P))
        right = sum(int(v) << (17*j) for j,v in enumerate((a*c[:,1]-b*c[:,0])%P))
        cut_data.append(f"  ⟨{s}, {m}, {e}, {p}, {tail}, {offset}, {x}, {y}, {delta}, {left}, {right}⟩")
    data.append("private def cutData : Array CutData := #[\n" + ",\n".join(cut_data) + "]")
    table = sorted(map(encode,normalize(a3)))
    data.append("private def rayTable3 : Array Nat := #[\n" +
                ",\n".join("  " + ", ".join(map(str,table[j:j+12]))
                           for j in range(0,len(table),12)) + "]")
    data.append("private def rayChunks3 : Array (Array Nat) := #[\n" +
                ",\n".join("  #[" + ", ".join(map(str, table[j:j+30])) + "]"
                           for j in range(0,len(table),30)) + "]")
    ray_indices = {int(code): j for j, code in enumerate(table)}
    a3 = normalize(a3)
    order_names = []
    for k, (shift, mask, phase, x, y) in enumerate(chosen):
        raw = quotient(branch(cols, 4, shift, mask, phase), a3, (x,y))
        leads = (raw != 0).argmax(axis=1)
        inverse = INV[raw[np.arange(len(raw)), leads]]
        q = normalize(raw)
        indexes = sorted(range(len(a3)), key=lambda j:
            (tuple(reversed(q[j])), encode(a3[j])))
        order = [ray_indices[encode(a3[j])] + 2048*int(inverse[j]) for j in indexes]
        packed = [sum(pos << (28*i) for i,pos in enumerate(order[j:j+30]))
                  for j in range(0,len(order),30)]
        name = f"order{k}"
        order_names.append(name)
        data.append(f"private def {name} : List Nat := [" +
                    ",\n  ".join(map(str,packed)) + "]")
    data.append("private def orderTable : Array (List Nat) := #[" +
                ", ".join(order_names) + "]")
    witness = {}
    ray_codes = list(map(encode,normalize(a4)))
    for j,cut in enumerate(chosen):
        witness.update({ray_codes[i]:j+1 for i in np.where(coverage[cut])[0]})
    for code in ray_codes:
        witness.setdefault(code, 0)
    masks = []
    shape3 = []
    shape4 = []
    for n, target in [(3,shape3), (4,shape4)]:
        for pm in range(1 << n):
            entries = []
            for d,pts in charts(n,pm):
                cs = [16]*(1<<n)
                for t,x in enumerate(pts):
                    cs[x] = t
                entries.append("["+", ".join(map(str,cs))+"]")
            target.append("  [\n    " + ",\n    ".join(entries) + "]")
    data.append("private def shapeTable3 : Array (List (List Nat)) := #[\n"+",\n".join(shape3)+"]")
    data.append("private def shapeTable4 : Array (List (List Nat)) := #[\n"+",\n".join(shape4)+"]")
    for pm in range(16):
        support_rows = []
        for d,points in charts(4, pm):
            width = 1 << (d*(d-1)//2)
            packed = [sum(witness[chart_code(d,points,linear,cross)] << (7*cross)
                          for cross in range(width)) for linear in range(4**d)]
            support_rows.append("    #[\n      " +
                ",\n      ".join(", ".join(map(str,packed[j:j+8])) for j in range(0,len(packed),8)) + "]")
        masks.append("  #[\n" + ",\n".join(support_rows) + "]")
    for j, mask_rows in enumerate(masks):
        data.append(f"private def witnessTable{j} : Array (Array Nat) := {mask_rows.lstrip()}")
    data.append("private def witnessTable : Array (Array (Array Nat)) := #[" +
                ", ".join(f"witnessTable{j}" for j in range(16)) + "]")
    if path is not None:
        path = Path(path)
        src = path.read_text()
        start, end = "-- BEGIN GENERATED DATA", "-- END GENERATED DATA"
        path.write_text(src[:src.index(start)] + start + "\n\n" + "\n\n".join(data) +
                        "\n\n" + src[src.index(end):])
    else:
        print("\n\n".join(data))

if __name__ == "__main__":
    if sys.argv[1:2] != ["emit"] or len(sys.argv) > 3:
        raise SystemExit("usage: generate.py emit [PATH]")
    emit(sys.argv[2] if len(sys.argv) == 3 else None)
