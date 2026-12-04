"""Generate the Branch1 finite-field certificate tables."""
from argparse import ArgumentParser
from itertools import combinations, product
from pathlib import Path
import numpy as np

P = 65537
PHASE = np.array([1, 256, 65536, 65281, 0], dtype=np.int64)


def atlas(n, raw=False):
    vectors = []
    shapes = []
    for mask in range(1 << n):
        for pivots in [tuple(j for j in range(n) if mask >> j & 1)]:
            d = len(pivots)
            pivot_mask = sum(1 << j for j in pivots)
            other = [x for x in range(1 << n) if not x & pivot_mask]
            for base in other:
                for dirs in product(other, repeat=d):
                    dirs = [x | (1 << j) for x, j in zip(dirs, pivots)]
                    support = [base] * (1 << d)
                    for x in range(1 << d):
                        for j in range(d):
                            if x >> j & 1:
                                support[x] ^= dirs[j]
                    shapes.append((d, support))
                    for cross in range(1 << (d * (d - 1) // 2)):
                        for linear in range(4**d):
                            v = [4] * (1 << n)
                            for x, k in enumerate(support):
                                exp = sum((linear >> (2*j) & 3) for j in range(d) if x >> j & 1)
                                exp += 2 * sum((cross >> (j*(j-1)//2+i) & 1)
                                               for j in range(d) for i in range(j)
                                               if x >> i & 1 and x >> j & 1)
                                v[k] = exp % 4
                            vectors.append(v)
    a = np.array(vectors, dtype=np.int64)
    if raw:
        return a, shapes
    start = (a != 4).argmax(axis=1)
    a = np.where(a == 4, 4, (a-a[np.arange(len(a)),start,None])%4)
    return np.unique(a, axis=0), shapes


def project(cols, rays):
    a, b = next((a, b) for a, b in combinations(range(cols.shape[1]), 2)
                if (cols[0,a]*cols[1,b]-cols[1,a]*cols[0,b]) % P)
    d = (cols[0,a]*cols[1,b]-cols[1,a]*cols[0,b]) % P
    qa = (cols[1,b]*cols[0]-cols[0,b]*cols[1]) % P
    qb = (cols[0,a]*cols[1]-cols[1,a]*cols[0]) % P
    q = (d*rays-rays[:,a,None]*qa-rays[:,b,None]*qb) % P
    return q, a, b


def first_columns():
    def parity(x, b):
        return int(PHASE[x.bit_count()//2]) if x.bit_count() % 2 == b else 0
    return np.array([[parity(2*x,b)-(-1)**((x & 7).bit_count())*parity(2*x+1,b)
                      for x in range(16)] for b in range(2)]) % P


def all_cuts():
    for s in range(16):
        for m in range(16):
            if not s and not m:
                continue
            for phase in range((s & m).bit_count()%2, 4, 2):
                pivot = ((s or m) & -(s or m)).bit_length()-1
                if s:
                    tail, offset = 0, 0
                else:
                    tail = (m % (1<<pivot)) | (m >> (pivot+1) << pivot)
                    offset = 1 - phase//2
                yield (s,m,phase,pivot,tail,offset)


def action(cut):
    s,m,phase,_,_,_ = cut
    return np.array([int(PHASE[phase])* (-1)**((x&m).bit_count()) for x in range(16)])


def restricted(cols, cut):
    s,_,_,pivot,tail,offset = cut
    factor = action(cut)
    x = np.array([(j % (1 << pivot)) | (j >> pivot << (pivot+1))
                  | ((((j & tail).bit_count()+offset)%2) << pivot) for j in range(8)])
    return (cols[:,x]-cols[:,x^s]*factor[x]) % P


def normalize(v):
    inv = np.array([pow(int(k),-1,P) if k else 0 for k in v[np.arange(len(v)), (v != 0).argmax(axis=1)]])
    return v * inv[:, None] % P


def rank(vectors):
    a = np.array(vectors, dtype=np.int64)
    rank = 0
    for j in range(a.shape[1]):
        nz = np.flatnonzero(a[rank:, j])
        if not len(nz):
            continue
        k = rank + nz[0]
        a[[rank,k]] = a[[k,rank]]
        a[rank] = a[rank] * pow(int(a[rank,j]),-1,P) % P
        a[rank+1:] = (a[rank+1:] - a[rank+1:,j,None]*a[rank]) % P
        rank += 1
    return rank


def cuts_and_survivors():
    exps3,_ = atlas(3)
    r3 = PHASE[exps3]
    exps4,_ = atlas(4)
    r4 = PHASE[exps4]
    original = first_columns()
    cuts, fixes = [], []
    for cut in all_cuts():
        cols = restricted(original, cut)
        try:
            q, _, _ = project(cols, r3)
        except StopIteration:
            continue
        if (q == 0).all(axis=1).any():
            continue
        _, inv, counts = np.unique(normalize(q), axis=0, return_inverse=True, return_counts=True)
        if any(rank(np.concatenate([r3[inv==k],cols])) == rank(r3[inv==k])
               for k in np.flatnonzero(counts>2)):
            continue
        cuts.append(cut)
        fixes.append(((action(cut)*r4[:,np.arange(16)^cut[0]]) % P == r4).all(axis=1))
    fixes = np.array(fixes)
    remaining = r4[~fixes.any(axis=0)]
    print('counts', len(r3), len(r4), len(cuts), len(remaining), flush=True)
    assert (len(r3), len(r4), len(cuts), len(remaining)) == (1080, 36720, 436, 32)
    return original, cuts, fixes, exps3, exps4


def pack(xs, width):
    return sum(int(x) << (width*i) for i, x in enumerate(xs))


def pivot_rows(cols):
    _, a, b = project(cols, cols)
    return a, b


def kernel(rows):
    mat = np.array(rows, dtype=np.int64).copy()
    height, width = mat.shape
    pivots = []
    for col in range(width):
        row = len(pivots)
        nz = np.flatnonzero(mat[row:, col])
        if not len(nz):
            continue
        pick = row + nz[0]
        mat[[row, pick]] = mat[[pick, row]]
        mat[row] = mat[row] * pow(int(mat[row, col]), -1, P) % P
        for r in range(height):
            if r != row:
                mat[r] = (mat[r] - mat[r,col]*mat[row]) % P
        pivots.append(col)
    normals = []
    for col in range(width):
        if col not in pivots:
            v = np.zeros(width, dtype=np.int64)
            v[col] = 1
            v[pivots] = -mat[:len(pivots),col] % P
            normals.append(v)
    return np.array(normals)


RNG = np.random.default_rng(25441)


def pencil(cols, rays, extra):
    space = np.concatenate([cols, extra])
    ns = kernel(space)
    projections = rays @ ns.T % P
    while True:
        f = RNG.integers(0, P, len(ns))
        lead = projections @ f % P
        if (lead == 0).any():
            continue
        g = RNG.integers(0, P, len(ns))
        second = projections @ g % P
        keys = second * np.array([pow(int(a),-1,P) for a in lead]) % P
        uniques, counts = np.unique(keys, return_counts=True)
        exceptions = []
        for key in uniques[counts>2]:
            ns2 = kernel(np.concatenate([extra, rays[keys == key]]))
            if len(ns2) == 0:
                break
            valid = ns2[((ns2 @ cols.T % P) != 0).any(axis=1)]
            if len(valid) == 0:
                break
            exceptions.append((key, pack(valid[0],17)))
        else:
            ps = ', '.join(f'({k}, 0x{v:x})' for k,v in exceptions)
            entries = sorted((int(key), i) for i, key in enumerate(keys))
            encoded = [(key << 11) | i for key, i in entries]
            chunks = ', '.join(hex(pack(encoded[i:i+32], 28)) for i in range(0,len(encoded),32))
            return f'⟨0x{pack(f@ns%P,17):x}, 0x{pack(g@ns%P,17):x}, [{ps}], #[{chunks}]⟩'


def basis_key(cols):
    a,b = pivot_rows(cols)
    d = (cols[0,a]*cols[1,b]-cols[0,b]*cols[1,a]) % P
    v = np.stack([(cols[1,b]*cols[0]-cols[0,b]*cols[1]) % P,
                  (cols[0,a]*cols[1]-cols[1,a]*cols[0]) % P])
    return tuple((v*pow(int(d),-1,P)%P).flatten())


GATE_PERMS = [np.array([0,2,1,3,4,6,5,7]), np.array([0,1,4,5,2,3,6,7]),
              np.arange(8)^1, np.arange(8), np.arange(8)]
GATE_PHASES = [np.ones(8,dtype=np.int64)]*3 + [PHASE[np.arange(8)&1], PHASE[3*(np.arange(8)&1)]]
INVERSE = [0,1,2,4,3]


def apply_gate(cols, gate):
    return cols[:,GATE_PERMS[gate]]*GATE_PHASES[gate]%P


def measurement_orbits(column_pairs):
    reps, lookup = [], {}
    for index, cols in enumerate(column_pairs):
        key = basis_key(cols)
        if key in lookup:
            continue
        representative = len(reps)
        reps.append(index)
        todo = [(cols, [])]
        lookup[key] = representative, []
        for pair, path in todo:
            for gate in range(5):
                moved = apply_gate(pair, gate)
                moved_key = basis_key(moved)
                if moved_key not in lookup:
                    back = [INVERSE[gate], *path]
                    lookup[moved_key] = representative, back
                    todo.append((moved, back))
    return reps, lookup


def output_tables(output):
    cols, cuts, fixes, a3, a4 = cuts_and_survivors()
    a3 = np.array(sorted(a3, key=lambda a: pack(a,3)))
    survivors = a4[~fixes.any(axis=0)]
    alive = [pack(v,3) for v in survivors]
    raw4, shapes4 = atlas(4, raw=True)
    ray_idx = {tuple(v): k for k,v in enumerate(a4)}
    found = fixes.argmax(axis=0)
    normalized = raw4.copy()
    start = (normalized != 4).argmax(axis=1)
    normalized = np.where(normalized == 4, 4, (normalized-normalized[np.arange(len(normalized)),start,None])%4)
    out = []
    def array(name, typ, items, wrap=1):
        out.append(f'private def {name} : Array {typ} := #[')
        for i in range(0, len(items), wrap):
            out.append('  ' + ', '.join(items[i:i+wrap]) + (',' if i+wrap<len(items) else ''))
        out.append(']\n')
    def word_table(words):
        chunks = ', '.join(hex(pack(words[i:i+32],48)) for i in range(0,len(words),32))
        return f'⟨{len(words)}, #[{chunks}]⟩'
    out.append(f'private def atlasThree : WordTable := {word_table([pack(v,3) for v in a3])}\n')
    out.append(f'private def survivorWords : WordTable := {word_table(alive)}\n')
    array('survivorOthers', 'WordTable', [word_table(alive[:i]+alive[i+1:]) for i in range(len(alive))])
    data = []
    col_pairs = [restricted(cols, cut) for cut in cuts]
    reps, lookup = measurement_orbits(col_pairs)
    print("measurement orbits", len(reps), flush=True)
    assert len(reps) == 24
    rep_data = []
    for j,i in enumerate(reps):
        c = col_pairs[i]
        a,b = pivot_rows(c)
        name = f'repPencil{j}'
        cert = pencil(c, PHASE[a3], np.empty((0,8),dtype=np.int64))
        out.append(f'private def {name} : Pencil := {cert}\n')
        rep_data.append(f'⟨{a}, {b}, 0x{pack(c[0],17):x}, 0x{pack(c[1],17):x}, {name}⟩')
    array('representatives', 'RepData', rep_data)
    codes = []
    for cut, c in zip(cuts, col_pairs):
        s,m,ph,p,t,o = cut
        ci = s + (m<<4) + (ph<<8) + (p<<10) + (t<<12) + (o<<15)
        codes.append(ci)
        rep, path = lookup[basis_key(c)]
        moved = c
        for gate in path:
            moved = apply_gate(moved, gate)
        a,b = pivot_rows(moved)
        target = col_pairs[reps[rep]]
        det = int((moved[0,a]*moved[1,b]-moved[0,b]*moved[1,a])%P)
        coefficients = []
        for row in target:
            coefficients += [int((row[a]*moved[1,b]-row[b]*moved[1,a])*pow(det,-1,P)%P),
                             int((row[b]*moved[0,a]-row[a]*moved[0,b])*pow(det,-1,P)%P)]
        path_s = ', '.join(map(str,path))
        data.append(f'⟨{rep}, [{path_s}], 0x{pack(c[0],17):x}, 0x{pack(c[1],17):x}, '
                    f'0x{pack(coefficients,17):x}⟩')
    array('cutTable', 'CutData', data)
    array('cutWords', 'Nat', [hex(pack(codes[i:i+16],16)) for i in range(0,len(codes),16)])
    r4 = PHASE[survivors]
    out.append(f'private def finalBasePencil : Pencil := {pencil(cols, r4, np.empty((0,16),dtype=np.int64))}\n')
    array('finalPencils', 'Pencil', [
        pencil(cols, np.delete(r4,k,axis=0), r4[k:k+1]) for k in range(len(r4))])
    # For each chart and cross term, one packed list of fixing cut indices.
    # The marker 511 denotes one of the 32 surviving rays.
    witness_rows = []
    chart_rows = []
    start = 0
    for d,support in shapes4:
        coords = [16]*16
        for j,x in enumerate(support):
            coords[x] = j
        chart_rows.append(f'({d}, [{", ".join(map(str,coords))}])')
        rows = []
        for cross in range(1 << (d*(d-1)//2)):
            witnesses = []
            for _ in range(4**d):
                k = ray_idx[tuple(normalized[start])]
                witnesses.append(found[k] if fixes[:,k].any() else 511)
                start += 1
            rows.append(hex(pack(witnesses,9)))
        witness_rows.append('#[' + ', '.join(rows) + ']')
    assert start == len(raw4)
    array('chartTable', '(Nat × List Nat)', chart_rows, 2)
    array('pruningWitnesses', '(Array Nat)', witness_rows)
    array('mainColumnWords', 'Nat', [hex(pack(c,17)) for c in cols])
    output.write_text('\n'.join(out)+'\n')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path, help='path for the generated Lean table declarations')
    output_tables(parser.parse_args().output)
