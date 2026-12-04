from pathlib import Path
import runpy
import numpy as np

root=Path("LeanWorkspace/Proofs/O2M3")
output=Path("/tmp/branch5_data.lean")
g=runpy.run_path("Scratch/O2M3/Branch5/generate.py")
d=np.load('/tmp/o2m3-branch5-data.npz')
p=g['PRIME']
codes3, rays3=g['atlas'](3)
codes4, rays4=g['atlas'](4)
left=np.count_nonzero(rays4,axis=1)>2
fixed=d['fixed']
chosen=[]
while left.any():
    best=int((fixed & left).sum(axis=1).argmax())
    assert np.any(fixed[best] & left)
    chosen.append(best)
    left &= ~fixed[best]
chosen=sorted(chosen)
rng=np.random.default_rng(12342)
rows=[]
for idx in chosen:
    s,m,t,a,b=map(int,d['cuts'][idx])
    cols=g['branch'](d['cols'],s,m,t,4)
    u,v=cols
    determinant=(u[a]*v[b]-u[b]*v[a])%p
    q=g['quotient'](cols,rays3)[1]
    zeros=~q.any(axis=1)
    # Test ranks on the canonical rays to speed up the generator.
    normalized=g['normalize'](rays3)
    canon=np.unique(normalized,axis=0,return_index=True)[1]
    for attempt in range(2000):
        random=rng.integers(0,p,size=(8,2))
        weights=determinant*random
        weights[a]-=(v[b]*u-u[b]*v)@random
        weights[b]-=(u[a]*v-v[a]*u)@random
        weights%=p
        assert not (cols @ weights % p).any()
        image=rays3 @ weights % p
        if np.any(~image.any(axis=1) != zeros):
            continue
        keys=g['normalize'](image[canon])
        order=np.lexsort((keys[:,1],keys[:,0]))
        keys=keys[order]
        indices=canon[order]
        starts=np.r_[0,np.flatnonzero(np.any(keys[1:]!=keys[:-1],axis=1))+1,len(keys)]
        base=list(np.flatnonzero(zeros[canon]))
        good=True
        for start,end in zip(starts,starts[1:]):
            indices_group=list(indices[start:end])
            if not keys[start].any():
                continue
            group=list(canon[base])+indices_group
            if len(group)>2 and g['rank'](rays3[group])>2:
                good=False
                break
        if good:
            break
    else:
        raise ValueError(idx)
    pack=lambda ns: sum(int(n)<< (17*i) for i,n in enumerate(ns))
    pivot=((s or m)&-(s or m)).bit_length()-1
    tail=0 if s else (m% (1<<pivot)) | ((m>>(pivot+1))<<pivot)
    offset=0 if s else 1-t//2
    rows.append(f"  ⟨{s}, {m}, {t}, {pivot}, {tail}, {offset}, {a}, {b}, {pack(weights[:,0])}, {pack(weights[:,1])}⟩")
lines=["private def measurements : List Measurement := [",",\n".join(rows),"]\n"]
print("Measurements",len(rows),flush=True)
code_idx={w:i for i,w in enumerate(codes4)}
# A witness index per (linear,cross) pair, packed into groups of 32.
shapes=[]
for dim,pivots,base,dirs in g['charts'](4):
    if dim<2:
        continue
    coords=[16]*16
    for active in range(1<<dim):
        coord=base
        for j,u in enumerate(dirs):
            if active>>j&1: coord^=u
        coords[coord]=active
    cross_count=2**(dim*(dim-1)//2)
    words=[]
    for i in range(4**dim*cross_count):
        linear,cross=divmod(i,cross_count)
        digits=[]
        for a in coords:
            if a==16:
                digits.append(0)
            else:
                exp=sum(linear>>(2*j)&3 for j in range(dim) if a>>j&1)
                exp+=2*sum((cross>>(k*(k-1)//2+j))&1 for k in range(dim) for j in range(k)
                           if a>>j&1 and a>>k&1)
                digits.append(exp%4+1)
        word=sum(v<<(3*j) for j,v in enumerate(digits))
        witness=next(i for i,index in enumerate(chosen) if fixed[index,code_idx[word]])
        words.append(witness)
    chunks=[sum(w<<(7*k) for k,w in enumerate(words[i:i+32])) for i in range(0,len(words),32)]
    shapes.append((dim,coords,chunks))
lines+=["private def charts : List Chart := [",",\n".join(
    f"  ⟨{dim}, {coords}, #[{', '.join(map(str,chunks))}]⟩" for dim,coords,chunks in shapes),"]\n"]
output.write_text("\n".join(lines))
print("Charts",len(shapes),flush=True)

atlas_chunks=[codes3[i:i+40] for i in range(0,len(codes3),40)]
lines=[f"private def atlasChunk{i} : List ℕ := {chunk}" for i,chunk in enumerate(atlas_chunks)]
lines+=["private def codeAtlas : Array ℕ := ("+" ++ ".join(f"atlasChunk{i}" for i in range(len(atlas_chunks)))+").toArray"]
for number,row in enumerate(rows):
    a,b=(int(x.rstrip("⟩")) for x in row.split(", ")[-2:])
    weights=np.array([[a>>(17*i)&131071,b>>(17*i)&131071] for i in range(8)],dtype=np.int64)
    values=rays3@weights%p
    keys=[(int(y)*pow(int(x),-1,p)%p+2) if x else int(bool(y)) for x,y in values]
    order=sorted(range(len(keys)),key=keys.__getitem__)
    pairs=[keys[i]*2048+i for i in order]
    chunks=[sum(k<<(28*j) for j,k in enumerate(pairs[i:i+24])) for i in range(0,len(pairs),24)]
    lines += [f"private def fiberData{number} : List ℕ := {chunks}"]
lines+=["private def fiberData : Array (List ℕ) := #["+", ".join(f"fiberData{i}" for i in range(len(rows)))+"]"]
Path('/tmp/branch5_fibers.lean').write_text("\n".join(lines)+"\n")
