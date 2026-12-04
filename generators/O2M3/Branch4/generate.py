"""Generate the packed arithmetic certificates embedded in Branch4.lean."""

from itertools import combinations, product
from random import Random
import sys
import numpy as np

P = 65537
PHASE = np.array([1, 256, 65536, 65281])
RNG = Random(173)

def parity(x):
    return x.bit_count() % 2

def atlas(n):
    for d in range(n + 1):
        for pivots in combinations(range(n), d):
            free = [j for j in range(n) if j not in pivots]
            words = [sum(1 << j for j, b in zip(free, bits) if b)
                     for bits in product(range(2), repeat=len(free))]
            for base in words:
                for tails in product(words, repeat=d):
                    dirs = [tail | (1 << j) for j, tail in zip(pivots, tails)]
                    support = [base] * (1 << d)
                    for t in range(1 << d):
                        for j in range(d):
                            if (t >> j) & 1:
                                support[t] ^= dirs[j]
                    yield pivots, base, dirs, support

def chart_rays(n, support):
    size = len(support)
    dim = size.bit_length() - 1
    pairs = [(i,j) for j in range(dim) for i in range(j)]
    arr = np.zeros((4**dim * 2**len(pairs), 2**n), dtype=np.int64)
    for t, coord in enumerate(support):
        phases = [(sum(((linear >> (2*j)) & 3) for j in range(dim) if t >> j & 1)
                   + 2 * sum((cross >> k) & 1 for k, (i,j) in enumerate(pairs)
                             if t >> i & 1 and t >> j & 1)) % 4
                  for linear in range(4**dim) for cross in range(2**len(pairs))]
        arr[:, coord] = PHASE[phases]
    return arr

def make_atlas(n):
    charts = list(atlas(n))
    return charts, [chart_rays(n, s) for _, _, _, s in charts]

def pauli(n, shift, mask, phase, vectors):
    return vectors[..., [x ^ shift for x in range(2**n)]] * [
        PHASE[(phase + 2*parity(mask & x)) % 4] for x in range(2**n)] % P

def cut_slice(n, shift, mask, phase):
    piv = ((shift or mask) & -(shift or mask)).bit_length() - 1
    points = []
    for x in range(2**(n-1)):
        y = (x % (1 << piv)) | (x // (1 << piv) << (piv + 1))
        if not shift:
            y |= ((1 + phase//2 + parity(y & mask)) % 2) << piv
        points.append(y)
    return points

def quotient(columns, vectors):
    for i,j in combinations(range(columns.shape[1]), 2):
        a,b = map(int, columns[:,i])
        c,d = map(int, columns[:,j])
        det = (a*d-b*c) % P
        if det:
            return (det * vectors - vectors[:,i,None] * (d*columns[0]-c*columns[1])
                    - vectors[:,j,None] * (a*columns[1]-b*columns[0])) % P
    return None

def normalize(arr):
    pivot = np.argmax(arr != 0, axis=1)
    inverses = np.array([pow(int(value), -1, P) if value else 1
                         for value in arr[np.arange(len(arr)), pivot]])
    return arr * inverses[:,None] % P

def rank(vectors):
    vectors = vectors.copy()
    r = 0
    for row in range(vectors.shape[1]):
        nonzeros = np.flatnonzero(vectors[r:, row])
        if not len(nonzeros):
            continue
        i = r + nonzeros[0]
        vectors[[r,i]] = vectors[[i,r]]
        lead = vectors[r,row]
        vectors[r+1:] = (lead * vectors[r+1:] -
                         vectors[r+1:,row,None] * vectors[r]) % P
        r += 1
        if r == len(vectors):
            break
    return r

def groups(keys):
    buckets = {}
    for i, key in enumerate(map(tuple, keys)):
        buckets.setdefault(key, []).append(i)
    return buckets

def all_cuts():
    return [(s,m,p) for s,m in product(range(16), repeat=2) if s or m
            for p in range(parity(s&m), 4, 2)]

def word(values, width):
    return sum(int(value) << (width*i) for i, value in enumerate(values))

def ray_code(vector):
    digits = {0: 0, **{int(x): i+1 for i,x in enumerate(PHASE)}}
    return word([digits[int(x)] for x in vector], 3)

def pivot_rows(columns):
    return next((i,j) for i,j in combinations(range(columns.shape[1]),2)
                if (int(columns[0,i])*int(columns[1,j])-int(columns[0,j])*int(columns[1,i])) % P)

def choose_forms(cols, rays, cap, anchor=None):
    size = cols.shape[1]
    proj = quotient(cols, np.eye(size, dtype=np.int64))
    if anchor is not None:
        a = anchor @ proj % P
        j = np.flatnonzero(a)[0]
        proj = (a[j] * proj - proj[:,j,None]*a) % P
    reduced = rays @ proj % P
    for _ in range(200):
        trial = np.array([[RNG.randrange(P) for _ in range(2)] for _ in range(size)])
        y = reduced @ trial % P
        if np.any(np.all(y == 0,axis=1)):
            continue
        gs = groups(normalize(y))
        if all(len(g)+(anchor is not None) <= cap or
               rank(rays[g] if anchor is None else np.vstack([anchor,rays[g]])) <= cap
               for g in gs.values()):
            return tuple(word(w,17) for w in (proj @ trial % P).T)
    raise RuntimeError('projection search failed')

def emit_order(n, fs, rays, skip=None):
    vals = rays @ np.array([[(f >> (17*i)) % 2**17 for f in fs] for i in range(n)]) % P
    rows = sorted((int(b)*pow(int(a),-1,P)%P+2 if a else 1, i)
                  for i,(a,b) in enumerate(vals) if i != skip)
    inverse = [0]*len(rays)
    for pos, (_,i) in enumerate(rows):
        inverse[i] = pos
    entries = [key*2048+i for key,i in rows]
    return f'  ({hex(word(entries, 28))},\n   {hex(word(inverse, 11))})'

def lean_list(xs):
    return '[' + ', '.join(str(x) for x in xs) + ']'

def array(xs):
    return '#[' + ', '.join(str(x) for x in xs) + ']'

def emit_atlas(n, charts, rays, index, fixed=None):
    groups = []
    current = []
    cost = 0
    for (pivots, base, dirs, support), vectors in zip(charts, rays):
        dim = len(pivots)
        n_cross = 2**(dim*(dim-1)//2)
        plan = [0]*(2**n)
        for t, x in enumerate(support):
            plan[x] = t+1
        coord = min(support)
        tags = []
        for v, norm in zip(vectors, normalize(vectors)):
            if fixed is None:
                code = index[tuple(norm)]*4 + list(PHASE).index(v[coord])
            else:
                j = fixed.get(tuple(norm))
                code = j if j is not None else 128 + index[tuple(norm)]*4 + list(PHASE).index(v[coord])
            tags.append(code)
        packing = [hex(word(tags[l:l+n_cross],13 if n == 3 else 8))
                   for l in range(0,len(tags),n_cross)]
        if current and cost+len(tags) > 240:
            groups.append(current)
            current = []
            cost = 0
        current.append(f'  (({lean_list(pivots)}, {base}, {lean_list(dirs)}), {hex(word(plan,5))}, {array(packing)})')
        cost += len(tags)
    if current:
        groups.append(current)
    print(f'private def rows{n} : Array (List (ChartRow {n})) := #[')
    print(',\n'.join('[\n' + ',\n'.join(g) + '\n]' for g in groups))
    print(']\n')
    return len(groups)

def main():
    charts3, rays3 = make_atlas(3)
    charts4, rays4 = make_atlas(4)
    atlas3 = np.unique(normalize(np.concatenate(rays3)), axis=0)
    all4 = np.unique(normalize(np.concatenate(rays4)), axis=0)
    parity_columns = np.array([[int(PHASE[x.bit_count()//2]) if parity(x) == b else 0
                                for x in range(32)] for b in range(2)])
    cols = ((parity_columns - pauli(5, 3, 12, 0, parity_columns)) % P)[:, ::2]
    strong = []
    for cut in all_cuts():
        images = ((cols - pauli(4, *cut, cols)) % P)[:,cut_slice(4, *cut)]
        q = quotient(images, atlas3)
        if q is None or np.any(~np.any(q, axis=1)):
            continue
        gs = groups(normalize(q))
        if all(len(g) <= 2 or rank(atlas3[g]) <= 2 for g in gs.values()):
            strong.append((cut,images))
    fixed = np.stack([np.all(pauli(4, *cut, all4) == all4, axis=1) for cut,_ in strong])
    live = ~np.any(fixed, axis=0)
    pending = ~live
    greedy = []
    labels = {}
    while np.any(pending):
        step = int(np.argmax(np.sum(fixed[:,pending], axis=1)))
        for i in np.flatnonzero(fixed[step] & pending):
            labels[tuple(all4[i])] = len(greedy)
        greedy.append(step)
        pending &= ~fixed[step]
    survivor = all4[live]
    assert len(greedy) == 88
    assert len(survivor) == 24
    print('private def phaseTables : Array (Array (ℕ × ℕ)) := #[')
    phases = []
    for d in range(5):
        pairs = [(i,j) for j in range(d) for i in range(j)]
        rows = []
        for t in range(16):
            ls = [sum(((l >> (2*j)) & 3) for j in range(d) if t >> j & 1) % 4
                  for l in range(4**d)]
            cs = [2*(sum((c>>k)&1 for k,(i,j) in enumerate(pairs)
                         if t>>i&1 and t>>j&1) % 2) for c in range(2**len(pairs))]
            rows.append(f'({hex(word(ls,2))}, {hex(word(cs,2))})')
        phases.append(array(rows))
    print(',\n'.join(phases))
    print(']\n')
    print(f'private def words3Packed : ℕ := {hex(word([ray_code(w) for w in atlas3], 24))}')
    print('private def words4 : Array ℕ := ' + array([hex(ray_code(w)) for w in survivor]))
    sizes = [emit_atlas(3, charts3, rays3, {tuple(v): i for i, v in enumerate(atlas3)}),
             emit_atlas(4, charts4, rays4, {tuple(v): i for i, v in enumerate(survivor)}, labels)]
    print('private def measurements : Array Measurement := #[')
    measures = []
    orders3 = []
    shifts, coefficients = [], []
    for i in greedy:
        (s,m,p), images = strong[i]
        pivot = ((s or m) & -(s or m)).bit_length()-1
        tail = 0 if s else (m % (1 << pivot)) | ((m >> (pivot+1)) << pivot)
        offset = 0 if s else 1-p//2
        signs = word([1 + (p + 2 * parity(m & x)) % 4 for x in range(16)], 3)
        shifts.append(s)
        coefficients.append(signs)
        a,b = choose_forms(images, atlas3,2)
        orders3.append(emit_order(8,(a,b),atlas3))
        r0,r1 = pivot_rows(images)
        measures.append(f'  ⟨{s}, {m}, {p}, {pivot}, {tail}, {offset}, {hex(signs)}, ({hex(a)}, {hex(b)}), ({r0}, {r1})⟩')
    print(',\n'.join(measures))
    print(']\n')
    final_forms = [choose_forms(cols,np.delete(survivor,i,axis=0),3,anchor)
                   for i,anchor in enumerate(survivor)]
    print('private def lastForms : Array (ℕ × ℕ) := #[')
    print(',\n'.join(f'  ({hex(a)}, {hex(b)})' for a,b in final_forms))
    print(']\n')
    proj = quotient(cols,np.eye(16,dtype=np.int64))
    while True:
        witness = proj @ np.array([RNG.randrange(P) for _ in range(16)]) % P
        if np.all(survivor @ witness % P):
            break
    print(f'private def separation : ℕ := {hex(word(witness,17))}')
    i,j = pivot_rows(cols)
    print(f'private def pivot4 : Fin 2 → Fin 16 := ![{i}, {j}]')
    print(f'private def packedShifts : ℕ := {hex(word(shifts, 4))}')
    print(f'private def packedSigns : ℕ := {hex(word(coefficients, 48))}')
    print('private def orders3 : Array OrderingData := #[')
    print(',\n'.join(orders3))
    print(']\n')
    print('private def orders4 : Array OrderingData := #[')
    print(',\n'.join(emit_order(16,fs,survivor,i) for i,fs in enumerate(final_forms)))
    print(']\n')
    print('block counts', sizes, file=sys.stderr)

if __name__ == '__main__':
    main()
