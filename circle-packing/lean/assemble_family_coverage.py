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
    p.add_argument('--orbit',action='store_true',help='allow any cyclic rotation or reflection of each canonical word')
    p.add_argument('--individual',action='store_true',help='also import the checked 332 individual exclusions')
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
    individual={m:set() for m in range(8,14)}
    if a.individual:
        d=a.artifacts/'individual'
        report=json.loads((d/'verification.json').read_text())
        assert {r['module'] for r in report['modules']}=={'VerifiedExclusions'}
        for f in d.glob('*.lean'):
            copy_module(d,f.stem)
        # Read the manifests of the original batches, not the claimed count.
        from assemble_exclusions import PLAN
        for m,start,limit,_ in PLAN:
            n=21-m
            expected=[w for w in words(n,m) if canonical(w) and not (m==13 and w in SURVIVORS)]
            individual[m].update(expected[start:start+limit])
        assert sum(map(len,individual.values()))==332
    for d in sorted(a.artifacts.glob('families*/exclusion-*')):
        s=json.loads((d/'summary.json').read_text())
        # This one relaxed test reuses the namespace of an individual
        # batch; it is redundant in the larger checked family union.
        if a.individual and (s['walls'],s['start'])==(10,48):continue
        v=json.loads((d/'verification.json').read_text())
        order=(d/'build-order.txt').read_text().splitlines()
        assert len(order)==len(set(order))
        assert set(order)=={r['module'] for r in v['modules']}
        assert not s['failures'] and len(s['certificates'])==s['selected']
        m=s['walls'];top=s.get('module',f"ExclusionBatchM{m}I{s['start']:05d}")
        assert top in order
        for name in order:
            copy_module(d,name)
        for row in s['certificates']:
            name=row.get('name',f"ExcludeM{m}I{row['index']:05d}")
            support=json.loads((d/(name+'.support.json')).read_text())
            assert support['word']==row['word']
            groups[m].append((top,name,row['large'],row['events'],support['requirements']))
    order=[];report={}
    for m,rs in groups.items():
        if not rs and not individual[m]:continue
        n=21-m
        candidates=[w for w in words(n,m) if canonical(w) and not (m==13 and w in SURVIVORS)]
        # For a canonical word, precompute each orientation and its
        # prefix sums once. An orientation is merely a proposed witness.
        oriented={}
        for w in candidates:
            variants=[w]
            if a.orbit:
                variants=list(dict.fromkeys(v[i:]+v[:i] for v in (w,w[::-1]) for i in range(n)))
            oriented[w]=[(v,list(accumulate(v+v,initial=0))) for v in variants]
        matched={}
        requirements={name:req for _,name,_,_,req in rs}
        for _,name,_,_,req in rs:
            found={}
            for w,vs in oriented.items():
                if w in individual[m]:continue
                for v,ps in vs:
                    if all(ps[i+(j-i)%n]-ps[i]>=k for i,j,k in req):
                        found[w]=v
                        break
            matched[name]=found
        assert len(matched)==len(rs)
        total=set(individual[m])
        for ms in matched.values():total.update(ms)
        pool={name:(top,large,events) for top,name,large,events,_ in rs}
        remaining=set(total)-individual[m];assigned=[]
        while remaining:
            name=max(sorted(pool),key=lambda name:
                (len(remaining & matched[name].keys())/max(1,pool[name][2]),
                 len(remaining & matched[name].keys())))
            gain=sorted(remaining & matched[name].keys());assert gain
            top,large,_=pool.pop(name)
            assigned.append((top,name,large,gain))
            remaining.difference_update(gain)
        module=f'VerifiedFamilyM{m}'
        lines=['import PrefixAllComplete']+(['import VerifiedExclusions'] if a.individual else [])+['import '+x for x in sorted({top for top,_,_,_ in assigned})]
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
        if individual[m]:
            lines += [f'def individualWords := VerifiedExclusions.words{m}',
                f'theorem individualWords_sound : ∀ w ∈ individualWords, PhysicalExclusion {n} w := VerifiedExclusions.excluded{m}']
            blocks.append('individualWords')
        for j,(_,name,large,ws) in enumerate(assigned):
            ns='CirclePacking21.'+name
            # Certify explicit orientation pairs, avoiding an expensive
            # existential search in the kernel for each canonical word.
            req='['+','.join(f'({i},{k},{v})' for i,k,v in requirements[name])+']'
            lines += [f'def support{j} : List (Fin {n} × Fin {n} × ℕ) := '+req,
                f'theorem support{j}_complete : ∀ i k : Fin {n}, {ns}.params.C i k = 0 ∨ (i,k,{ns}.params.C i k) ∈ support{j} := by decide +kernel',
                f'def sparse{j} (w : List ℕ) : Bool :=',
                f'  support{j}.all (fun r => decide (r.2.2 ≤ cyclicCount w r.1.val r.2.1.val))',
                f'theorem sparse{j}_sound (w : List ℕ) (hw : sparse{j} w = true) : ∀ i k : Fin {n}, {ns}.params.C i k ≤ cyclicCount w i.val k.val := by',
                '  intro i k',
                f'  rcases support{j}_complete i k with hz | hm',
                '  · rw [hz]; exact Nat.zero_le _',
                f'  · exact of_decide_eq_true (List.all_eq_true.mp hw (i,k,{ns}.params.C i k) hm)',
                f'def accepts{j} (p : List ℕ × List ℕ) : Bool :=',
                f'  decide (p.1.length = {n} ∧ p.2 ∈ CirclePacking21.Composition.orbitWords p.1 ∧ {ns}.params.m = p.2.sum ∧ sparse{j} p.2 = true)',
                f'theorem accepts{j}_sound (p : List ℕ × List ℕ) (hw : accepts{j} p = true) : PhysicalExclusion {n} p.1 := by',
                f'  have hh : p.1.length = {n} ∧ p.2 ∈ CirclePacking21.Composition.orbitWords p.1 ∧ {ns}.params.m = p.2.sum ∧ sparse{j} p.2 = true := of_decide_eq_true hw',
                f'  apply CirclePacking21.NecessaryGeometry.TerminalTransfer.orbit_exclusion_transport (by decide : 8 ≤ {n} ∧ {n} ≤ 13) p.1 p.2 hh.1 hh.2.1',
                f'  exact {ns}.physical_family_exclusion'+(' PrefixAllComplete.large' if large else '')+f' p.2 hh.2.2.1 (sparse{j}_sound p.2 hh.2.2.2)']
            for start in range(0,len(ws),32):
                tag=f'block{j}_{start//32}'
                pairs='['+','.join('('+list_text([w])[1:-1]+','+list_text([matched[name][w]])[1:-1]+')' for w in ws[start:start+32])+']'
                lines += [f'def {tag}Pairs : List (List ℕ × List ℕ) := '+pairs,
                          f'def {tag} : List (List ℕ) := {tag}Pairs.map Prod.fst',
                          f'theorem {tag}_checked : {tag}Pairs.all accepts{j} = true := by decide +kernel',
                          f'theorem {tag}_sound : ∀ w ∈ {tag}, PhysicalExclusion {n} w := by',
                          f'  intro w hw',
                          f'  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hw',
                          f'  exact accepts{j}_sound p (List.all_eq_true.mp {tag}_checked p hp)']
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
        (a.out/(module+'.residual.json')).write_text(json.dumps(sorted(set(candidates)-total)))
        report[m]={'residual_words':len(set(candidates)-total),'input_witnesses':len(rs),'selected_witnesses':len(assigned),'individual_words':len(individual[m]),'distinct_words':len(total)}
        print('Proposed family union',m,report[m],flush=True)
    assert order
    (a.out/'build-order.txt').write_text('\n'.join(order)+'\n')
    (a.out/'family-union.json').write_text(json.dumps(report,indent=2)+'\n')

if __name__=='__main__':main()
