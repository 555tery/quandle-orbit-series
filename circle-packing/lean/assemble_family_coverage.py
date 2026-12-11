#!/usr/bin/env python3
"""Union independently verified family witnesses without repeating replay.

Python chooses a disjoint assignment; Lean verifies every actual count
inequality, all exclusions and the resulting distinct word count.
"""
import argparse
import json
import shutil
from itertools import accumulate
from pathlib import Path
from audit_cyclic_layouts import words, canonical

SURVIVORS={
    (0,1,2,2,2,2,2,2),(0,2,1,2,2,2,2,2),(0,2,2,1,2,2,2,2),
    (0,2,2,2,1,2,2,2),(1,1,1,2,2,2,2,2),(1,1,2,1,2,2,2,2),
    (1,1,2,2,1,2,2,2)}

def list_text(ws):
    return '['+','.join('['+','.join(map(str,w))+']' for w in ws)+']'

def main():
    p=argparse.ArgumentParser()
    p.add_argument('artifacts',type=Path)
    p.add_argument('out',type=Path)
    a=p.parse_args()
    a.out.mkdir(parents=True,exist_ok=False)
    def copy_module(d,name):
        for suffix in ('.lean','.olean'):
            src=d/(name+suffix)
            dst=a.out/src.name
            assert src.is_file(),src
            if dst.exists():
                assert dst.read_bytes()==src.read_bytes(),dst
            else:
                shutil.copy2(src,dst)
    prefix=a.artifacts/'prefix'
    for f in prefix.glob('*.lean'):
        copy_module(prefix,f.stem)
    assert (a.out/'PrefixAllComplete.olean').is_file()
    groups={m:[] for m in range(8,14)}
    for d in sorted(a.artifacts.glob('families*/exclusion-*')):
        s=json.loads((d/'summary.json').read_text())
        v=json.loads((d/'verification.json').read_text())
        order=(d/'build-order.txt').read_text().splitlines()
        assert len(order)==len(set(order))
        assert set(order)=={r['module'] for r in v['modules']}
        assert not s['failures'] and len(s['certificates'])==s['selected']
        m=s['walls'];top=f"ExclusionBatchM{m}I{s['start']:05d}"
        assert top in order
        for name in order:
            copy_module(d,name)
        for row in s['certificates']:
            name=f"ExcludeM{m}I{row['index']:05d}"
            support=json.loads((d/(name+'.support.json')).read_text())
            assert support['word']==row['word']
            groups[m].append((top,name,row['large'],row['events'],support['requirements']))
    order=[];report={}
    for m,rs in groups.items():
        if not rs:continue
        n=21-m
        candidates=[(w,list(accumulate(w+w,initial=0))) for w in words(n,m)
                    if canonical(w) and not (m==13 and w in SURVIVORS)]
        matched={name:{w for w,ps in candidates if all(ps[i+(j-i)%n]-ps[i]>=k for i,j,k in req)}
                 for _,name,_,_,req in rs}
        assert len(matched)==len(rs)
        total=set().union(*matched.values())
        pool={name:(top,large,events) for top,name,large,events,_ in rs}
        remaining=set(total);assigned=[]
        while remaining:
            name=max(sorted(pool),key=lambda name:
                (len(remaining & matched[name])/max(1,pool[name][2]),
                 len(remaining & matched[name])))
            gain=sorted(remaining & matched[name]);assert gain
            top,large,_=pool.pop(name)
            assigned.append((top,name,large,gain))
            remaining.difference_update(gain)
        module=f'VerifiedFamilyM{m}'
        lines=['import PrefixAllComplete']+['import '+x for x in sorted({top for top,_,_,_ in assigned})]
        lines+=['open CirclePacking21.NecessaryGeometry CirclePacking21.ReplayRules',
                'set_option maxHeartbeats 0','set_option maxRecDepth 100000',
                f'namespace {module}',
                'theorem combine (u v : List (List ℕ))',
                f'    (hu : ∀ w ∈ u, PhysicalExclusion {n} w)',
                f'    (hv : ∀ w ∈ v, PhysicalExclusion {n} w) :',
                f'    ∀ w ∈ u ++ v, PhysicalExclusion {n} w := by',
                '  intro w hw',
                '  rcases List.mem_append.mp hw with hh | hh',
                '  · exact hu w hh','  · exact hv w hh']
        blocks=[]
        for j,(_,name,large,ws) in enumerate(assigned):
            ns='CirclePacking21.'+name
            lines += [f'def accepts{j} (w : List ℕ) : Bool :=',
                f'  decide ({ns}.params.m = w.sum ∧ ∀ i j : Fin {n}, {ns}.params.C i j ≤ cyclicCount w i.val j.val)',
                f'theorem accepts{j}_sound (w : List ℕ) (hw : accepts{j} w = true) : PhysicalExclusion {n} w := by',
                f'  have hh : {ns}.params.m = w.sum ∧ ∀ i j : Fin {n}, {ns}.params.C i j ≤ cyclicCount w i.val j.val := of_decide_eq_true hw',
                f'  exact {ns}.physical_family_exclusion'+(' PrefixAllComplete.large' if large else '')+' w hh.1 hh.2']
            for start in range(0,len(ws),32):
                tag=f'block{j}_{start//32}'
                lines += [f'def {tag} : List (List ℕ) := '+list_text(ws[start:start+32]),
                          f'theorem {tag}_checked : {tag}.all accepts{j} = true := by decide +kernel',
                          f'theorem {tag}_sound : ∀ w ∈ {tag}, PhysicalExclusion {n} w := by',
                          f'  intro w hw; exact accepts{j}_sound w (List.all_eq_true.mp {tag}_checked w hw)']
                blocks.append(tag)
        level=0
        while len(blocks)>1:
            nxt=[]
            for j in range(0,len(blocks),2):
                if j+1==len(blocks):nxt.append(blocks[j]);continue
                u,v=blocks[j:j+2]
                tag=f'merge{level}_{j//2}'
                lines += [f'def {tag} := {u} ++ {v}',
                          f'theorem {tag}_sound : ∀ w ∈ {tag}, PhysicalExclusion {n} w :=',
                          f'  combine {u} {v} {u}_sound {v}_sound']
                nxt.append(tag)
            blocks=nxt;level+=1
        lines += [f'def coveredWords := {blocks[0]}',
                  f'theorem covered : ∀ w ∈ coveredWords, PhysicalExclusion {n} w := {blocks[0]}_sound',
                  f'theorem count : coveredWords.length = {len(total)} ∧ coveredWords.Nodup := by decide +kernel',
                  '#print axioms covered','#print axioms count',f'end {module}']
        (a.out/(module+'.lean')).write_text('\n'.join(lines)+'\n')
        (a.out/(module+'.words.json')).write_text(json.dumps(sorted(total)))
        order.append(module)
        report[m]={'input_witnesses':len(rs),'selected_witnesses':len(assigned),'distinct_words':len(total)}
        print('Proposed family union',m,report[m],flush=True)
    assert order
    (a.out/'build-order.txt').write_text('\n'.join(order)+'\n')
    (a.out/'family-union.json').write_text(json.dumps(report,indent=2)+'\n')

if __name__=='__main__':main()
