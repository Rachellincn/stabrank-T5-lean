"""Pack sets of linear phases and candidate fixing measurements for the chart checks."""
from pathlib import Path
import re

text=Path("/tmp/branch5_data.lean").read_text()
rows=text.split("private def charts :")[1].splitlines()[1:-1]
new=[]
for row in rows:
    prefix=row.split("#[")[0]
    dim=int(row.split("⟨")[1].split(",")[0])
    chunks=[int(c) for c in re.search(r"#\[([^]]+)",row)[1].split(",")]
    cross_count=2**(dim*(dim-1)//2)
    values=[(chunks[i//32]>>(7*(i%32)))%128 for i in range(4**dim*cross_count)]
    candidates=[]
    for cross in range(cross_count):
        group=sorted(set(values[cross::cross_count]))
        candidates.append(sum((index+1) << (7*k) for k,index in enumerate(group)))
    new.append(prefix+"#["+ ", ".join(map(str,candidates))+"]⟩")
lines=[]
for i in range(0,len(new),40):
    lines.append(f"private def chartsPart{i//40} : List Chart := [\n"+",\n".join(new[i:i+40])+"\n]")
lines.append("private def charts : List Chart := "+" ++ ".join(f"chartsPart{i}" for i in range(12)))
Path("/tmp/branch5_mask_charts.lean").write_text("\n\n".join(lines)+"\n")
for_name=[]
for d in range(5):
    n=4**d
    columns=[]
    for t in range(16):
        values=[sum((l>>(2*j)&3) for j in range(d) if t>>j&1) %4 for l in range(n)]
        columns += [sum(((value>>bit)&1)<<l for l,value in enumerate(values)) for bit in range(2)]
    packed=sum(c<<(i*n) for i,c in enumerate(columns))
    for_name.append(f"  | {d} => 0x{packed:x}")
Path("/tmp/branch5_linear_masks.lean").write_text(
    "private def packedPhaseMasks : ℕ → ℕ\n"+"\n".join(for_name)+"\n  | _ => 0\n")
