#!/usr/bin/env python3
"""Generate bounded, independently checked proofs of binary mask coverage."""
import argparse
from pathlib import Path
from generate_small14 import canonical_masks,rotated

def main():
    p=argparse.ArgumentParser()
    p.add_argument('out',type=Path);p.add_argument('--size',type=int,default=128)
    p.add_argument('--limit',type=int,default=16384)
    a=p.parse_args()
    a.out.mkdir(parents=True,exist_ok=True)
    canon=set(canonical_masks())
    names=[]
    for base in range(0,a.limit,a.size):
        end=min(a.limit,base+a.size)
        rows=[]
        for m in range(base,end):
            if 7<=m.bit_count()<=10:
                k,j,rev=min((rotated(m,j,rev),j,rev) for j in range(14) for rev in (False,True))
                assert k in canon
            else:k,j,rev=0,0,False
            rows.append(f'({k},{j},{str(rev).lower()})')
        name=f'Mask14_{base:05d}';names.append(name)
        src=f"""import CirclePacking21SmallReplay
open CirclePacking21.SmallReplay
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace {name}
def rows : Array MaskWitness14 := #[{','.join(rows)}]
theorem checked : maskBlockOK14 {base} rows := by decide +kernel
theorem covers (m : ℕ) (hlo : {base} ≤ m) (hhi : m < {end}) :
    maskCoverage14 m :=
  maskBlock_sound14 {base} rows checked m hlo (by simpa [rows] using hhi)
#print axioms covers
end {name}
"""
        (a.out/(name+'.lean')).write_text(src)
    name='Mask14Coverage'
    src='\n'.join('import '+n for n in names)+'\nopen CirclePacking21.SmallReplay\n'
    src+=f'theorem mask14Coverage (m : ℕ) (hm : m < {a.limit}) : maskCoverage14 m := by\n'
    for i,n in enumerate(names):
        base=i*a.size;end=min(a.limit,base+a.size)
        if i==len(names)-1:
            src+=f'  exact {n}.covers m (by omega) (by omega)\n'
        else:
            src+=f'  by_cases h{i} : m < {end}\n  · exact {n}.covers m (by omega) h{i}\n'
    src+='#print axioms mask14Coverage\n'
    (a.out/(name+'.lean')).write_text(src);names.append(name)
    (a.out/'build-order.txt').write_text('\n'.join(names)+'\n')
    print('mask coverage blocks',len(names)-1,'masks',a.limit)

if __name__=='__main__':main()
