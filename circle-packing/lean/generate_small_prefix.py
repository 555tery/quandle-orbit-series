#!/usr/bin/env python3
"""Export all archived 10--13-disk prefix exclusions.

Reuse the exact N14 angle oracle and path exporter, with a finer grid.
No floating-point comparison enters the proof.
"""
import argparse
from pathlib import Path
import json
import generate_small14 as g

PARAMS={10:(2813000,1391031,7,8),11:(2923800,1555718,7,8),
        12:(3029600,1709294,7,9),13:(3236000,1999907,8,9)}

def export(mask,B,Q,budget):
    lo=tuple(B if mask>>i&1 else 0 for i in range(g.N))
    hi=tuple(B if mask>>i&1 else Q for i in range(g.N))
    stack=[(lo,hi)];events=[]
    while stack:
        if len(events)>=budget:raise RuntimeError(f'budget exhausted for {mask}')
        l,h=stack.pop();r=g.rule(l,h)
        if r:events.append(('reject',r));continue
        i=max(range(g.N),key=lambda j:h[j]-l[j])
        if h[i]-l[i]<=1:raise RuntimeError(f'unresolved {mask}: {l,h}')
        c=(l[i]+h[i])//2
        stack.extend([(l[:i]+(c,)+l[i+1:],h),(l,h[:i]+(c,)+h[i+1:])])
        events.append(('split',i,c))
    return (lo,hi),events

def main():
    p=argparse.ArgumentParser()
    p.add_argument('n',type=int,choices=PARAMS);p.add_argument('out',type=Path)
    p.add_argument('--limit',type=int,default=10000)
    p.add_argument('--chunk',type=int,default=32)
    a=p.parse_args();n=a.n;B,Q,lo,hi=PARAMS[n]
    g.N=n;g.D=1000000;g.valid.cache_clear();g.angle.cache_clear()
    a.out.mkdir(parents=True,exist_ok=False)
    masks=[m for m in range(1<<n) if lo<=m.bit_count()<=hi
           and all(m<=g.rotated(m,i,r) for i in range(n) for r in (False,True))]
    names=[];stats=[]
    manifest=f'Prefix{n}Manifest'
    (a.out/(manifest+'.lean')).write_text(
        'import CirclePacking21SmallPrefix\nopen CirclePacking21.SmallReplay\nnamespace '+manifest+
        '\ndef masks : List ℕ := ['+','.join(map(str,masks))+']\nend '+manifest+'\n')
    names.append(manifest)
    selected=masks[:a.limit]
    for m in selected:
        root,ev=export(m,B,Q,100000)
        old,src=g.module(m,root,ev,a.chunk)
        name=f'Prefix{n}_{m:05d}'
        src=src.replace(old,name).replace('import CirclePacking21SmallReplay','import CirclePacking21SmallPrefix')
        src=src.replace('Box 14',f'Box {n}').replace('Event 14 (Rule 14)',f'Event {n} (Rule {n})')
        src=src.replace(f'root14 (walls14 {m})',f'smallRoot {B} {Q} (prefixWalls {n} {m})')
        src=src.replace('reject 1000','reject 1000000').replace('Feasible 1000','Feasible 1000000').replace('stream_exclusion 1000','stream_exclusion 1000000')
        (a.out/(name+'.lean')).write_text(src)
        names.append(name);stats.append({'mask':m,'events':len(ev)})
    # Independent finite mask blocks and final proof only for the full export.
    if selected==masks:
        blocks=[]
        for base in range(0,1<<n,128):
            end=min(1<<n,base+128);rows=[]
            for m in range(base,end):
                if lo<=m.bit_count()<=hi:
                    k,j,rev=min((g.rotated(m,j,r),j,r) for j in range(n) for r in (False,True))
                    assert k in masks
                else:k,j,rev=0,0,False
                rows.append(f'({k},{j},{str(rev).lower()})')
            name=f'Prefix{n}Mask_{base:05d}';blocks.append(name)
            src=f"""import {manifest}
open CirclePacking21.SmallReplay
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace {name}
def rows : Array (PrefixMaskWitness {n}) := #[{','.join(rows)}]
theorem checked : prefixMaskBlockOK {n} {lo} {hi} {manifest}.masks {base} rows := by decide +kernel
theorem covers (m : ℕ) (hlo : {base} ≤ m) (hhi : m < {end}) :
    PrefixMaskCoverage {n} {lo} {hi} {manifest}.masks m :=
  prefixMaskBlock_sound {n} {lo} {hi} {manifest}.masks {base} rows checked m hlo (by simpa [rows] using hhi)
#print axioms covers
end {name}
"""
            (a.out/(name+'.lean')).write_text(src)
        radial=names[1:];names+=blocks
        name=f'Prefix{n}Complete'
        out=['import '+x for x in names]
        out+=['open LeapsInBounds LeapsInBounds.CircleInCircle',
            'open CirclePacking21.SmallReplay CirclePacking21.Global CirclePacking21.Replay',
            'set_option maxHeartbeats 0','set_option maxRecDepth 100000',f'namespace {name}',
            f'theorem excluded (m : ℕ) (hm : m ∈ {manifest}.masks) : ¬ HasPoint (Feasible 1000000) (smallRoot {B} {Q} (prefixWalls {n} m)) := by',
            f'  simp only [{manifest}.masks,List.mem_cons,List.not_mem_nil,or_false] at hm',
            '  rcases hm with '+' | '.join(['rfl']*len(radial))]
        out+=['  · exact '+x+'.excluded' for x in radial]
        out += [f'theorem coverage (m : ℕ) (hm : m < 2^{n}) : PrefixMaskCoverage {n} {lo} {hi} {manifest}.masks m := by',
                '  norm_num at hm']
        for i,x in enumerate(blocks):
            end=min(1<<n,(i+1)*128)
            if i==len(blocks)-1:out.append(f'  exact {x}.covers m (by omega) (by omega)')
            else:out += [f'  by_cases h{i} : m < {end}',f'  · exact {x}.covers m (by omega) h{i}']
        out += [f'theorem rotation_checked : ∀ (a : Fin {n}) (rev : Bool), Function.Injective (prefixRotate a · rev) ∧',
                f'    ∀ z : Fin {n}, z.val = 0 → CirclePacking21.NecessaryGeometry.TerminalTransfer.wordWinding (prefixRotate a · rev) z rev := by',
                '  unfold Function.Injective CirclePacking21.NecessaryGeometry.TerminalTransfer.wordWinding','  decide +kernel',
                f'theorem lower : LowerBound {n} (1+({B}:ℝ)/1000000) := by',
                f'  convert lower{n}_of_boxes (prefix_exclusions 1000000 {B} {Q} {manifest}.masks rotation_checked (by decide) coverage excluded) using 1 <;> norm_num',
                '#print axioms lower',f'end {name}']
        (a.out/(name+'.lean')).write_text('\n'.join(out)+'\n');names.append(name)
    (a.out/'build-order.txt').write_text('\n'.join(names)+'\n')
    (a.out/'summary.json').write_text(json.dumps({'n':n,'classes':len(selected),'total_classes':len(masks),'events':sum(x['events'] for x in stats),'rows':stats},indent=2))
    print('n',n,'classes',len(selected),'of',len(masks),'events',sum(x['events'] for x in stats))
if __name__=='__main__':main()
