#!/usr/bin/env python3
"""Exact audit of cyclic layouts of the original weak gap words.

This is a reproducible finite index audit, not a Lean proof. It neither
changes the original radius search nor rejects any geometrical case.
"""
def words(n,m):
    if n==1:
        yield (m,)
    else:
        for a in range(m+1):
            for w in words(n-1,m-a):
                yield (a,)+w

def canonical(w):
    return all(w<=v[i:]+v[:i] for v in (w,w[::-1]) for i in range(len(w)))

def layout(w):
    core=[];before=[];walls=[];q=0
    for a in w:
        core.append(q);q+=1;before.append(len(walls))
        walls.extend(range(q,q+a));q+=a
    m=sum(w);n=len(w);L=n+m
    assert q==L and len(walls)==m
    assert sorted(core+walls)==list(range(L))
    assert all(a<b for a,b in zip(core,core[1:]))
    assert all(a<b for a,b in zip(walls,walls[1:]))
    def wall(j):
        return walls[j%m]+L*(j//m)
    arcs=0
    for i in range(n):
        for j in range(n):
            if i==j:continue
            C=before[j]-before[i]+(m if j<i else 0)
            assert C==sum(w[(i+k)%n] for k in range((j-i)%n))
            end=core[j]+(L if j<i else 0)
            assert core[i]<end<core[i]+L and end<2*L
            if C:
                ws=[wall(before[i]+z) for z in range(C)]
                assert core[i]<ws[0]<=ws[-1]<end
                assert all(a<b for a,b in zip(ws,ws[1:]))
                arcs+=1
        ws=[wall(before[i]+z) for z in range(m)]
        assert core[i]<ws[0]<=ws[-1]<core[i]+L
        assert all(a<b for a,b in zip(ws,ws[1:]))
    return arcs,n


def emit_manifests(root, out, smoke=False):
    """Extract the actual saved class lists, never synthesize missing rows.
    Lean independently enumerates the relevant shard via canonicalShard.
    Presence in an NPZ is NOT a geometric certificate."""
    import math
    import numpy as np
    from pathlib import Path
    from collections import defaultdict
    root,out=Path(root),Path(out)
    out.mkdir(parents=True,exist_ok=True)
    groups=defaultdict(set)
    for f in sorted(root.rglob('*.npz')):
        with np.load(f,allow_pickle=False) as z:
            if 'compositions' not in z.files: continue
            arr=z['compositions']
            if arr.ndim!=2: continue
            for row in arr:
                w=tuple(map(int,row))
                n=len(w);m=sum(w)
                if n+m==21 and 8<=m<=13 and min(w)>=0 and canonical(w):
                    groups[m,w[0],w[1]].add(w)
    for m in range(8,14):
        n=21-m
        pairs=[(a,b) for a in range(m+1) for b in range(m+1)]
        if smoke:
            # Select a nonempty, cheap shard, independent of solver outcomes.
            viable=[(a,b) for a,b in pairs if groups[m,a,b] and a+b<=m]
            assert viable, ('no archived words',m)
            pairs=[min(viable,key=lambda ab:math.comb(m-sum(ab)+n-3,n-3))]
        for a,b in pairs:
            archive=sorted(groups[m,a,b])
            word_text='['+','.join('['+','.join(map(str,w))+']' for w in archive)+']'
            tag=f'M{m}A{a}B{b}'
            src=f"""import CirclePacking21Composition
open CirclePacking21.Composition
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace CirclePacking21.Manifest{tag}
def archive : List (List ℕ) := {word_text}
theorem checked : manifestOK {n-2} {m} {a} {b} archive = true := by decide
#print axioms checked
end CirclePacking21.Manifest{tag}
"""
            (out/f'{tag}.lean').write_text(src)
        print('profile',m,'archive words',sum(len(v) for (mm,_,_),v in groups.items() if mm==m),'shards emitted',len(pairs))


def emit_certified_shard(root,out,m,a,b):
    """Replay every saved class of one prefix shard and assemble their
    actual Lean proof terms. The final equality is checked in Lean."""
    import numpy as np
    import json,sys,subprocess
    from pathlib import Path
    from generate_pruning_pilot import generate
    root,out=Path(root).resolve(),Path(out).resolve()
    out.mkdir(parents=True,exist_ok=True)
    assert 8<=m<=12, '13+8 requires the separate localization conclusion'
    n=21-m
    rows={}
    for f in sorted(root.glob('*.npz')):
        with np.load(f,allow_pickle=False) as z:
            if not {'compositions','results'}.issubset(z.files):continue
            for j,row in enumerate(z['compositions']):
                w=tuple(map(int,row))
                if len(w)==n and sum(w)==m and w[:2]==(a,b) and canonical(w):
                    result=list(map(int,z['results'][j]))
                    rows.setdefault(w,[]).append((f.name,j,result))
    expected=[w for w in words(n,m) if w[:2]==(a,b) and canonical(w)]
    assert sorted(rows)==expected, 'archive is missing one or more classes'
    mods=[]
    exporter=Path(__file__).with_name('export_pruning_pilot.py')
    for i,w in enumerate(expected):
        name=f'CaseM{m}A{a}B{b}I{i}'
        trace=out/(name+'.json')
        # Prefer archived rows that closed, then use the archived search
        # mode where identifiable. Never interpret a counter as a proof.
        # A failed replay is an explicit failure, not an exclusion.
        candidates=sorted(rows[w],key=lambda x:
            (x[2][2]!=0 or x[2][3]!=0,x[2][0],x[0]))
        batch,row,result=candidates[0]
        preferred=0 if batch.startswith(('search_','v3_')) else 1
        if batch.startswith('prop_'):
            parts=batch.removesuffix('.npz').split('_')
            if len(parts)>4 and parts[4] in ('0','1','2'):
                preferred=int(parts[4])
        print('replay class',w,'candidate',batch,row,result,'preferred mode',preferred,flush=True)
        modes=list(dict.fromkeys([preferred,0,1,2]))
        success=False
        for mode in modes:
            trace.unlink(missing_ok=True)
            run=subprocess.run([sys.executable,str(exporter),str(root),str(trace),
                '--batch',batch,'--row',str(row),'--mode',str(mode),
                '--max-nodes','100000','--max-prefix','9'])
            if run.returncode==0 and trace.is_file():
                success=True
                break
        assert success, ('no replay certificate',w,candidates)
        data=json.loads(trace.read_text())
        assert tuple(data['c'])==w and data['grid']==256 and not data.get('cover',False)
        generate(root,trace,out/(name+'.lean'),namespace=name)
        mods.append(name)
    tag=f'CertifiedM{m}A{a}B{b}'
    lines=[f'import {name}' for name in mods]
    lines+=['import CirclePacking21NecessaryGeometry',
        'open CirclePacking21.Composition CirclePacking21.NecessaryGeometry',
        'set_option maxHeartbeats 0','set_option maxRecDepth 100000',
        f'namespace CirclePacking21.{tag}',
        f'def Q (w : List ℕ) : Prop := ∀ r : Fin {n} → ℝ,',
        '  (∀ i, 0 ≤ r i ∧ r i ≤ (CirclePacking21.Table.q:ℝ)) →',
        '  ¬ WordFeasible 256 w (gridPoint 256 r)',
        'def cases : List {w // Q w} := [']
    lines+=['  ⟨CirclePacking21.'+name+'.gapWord, CirclePacking21.'+name+
             '.original_word_exclusion⟩'+(',' if i+1<len(mods) else '')
             for i,name in enumerate(mods)]
    lines+= [']',
        f'theorem checked : manifestOK {n-2} {m} {a} {b} (certifiedWords Q cases) = true := by decide',
        f'theorem complete (w : List ℕ) (hw : w ∈ canonicalShard {n-2} {m} {a} {b}) : Q w :=',
        '  certified_shard cases checked w hw',
        '#print axioms checked','#print axioms complete',f'end CirclePacking21.{tag}']
    (out/(tag+'.lean')).write_text('\n'.join(lines)+'\n')
    print('complete proof-bearing shard',m,a,b,'cases',len(mods))

if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser()
    p.add_argument('--archive')
    p.add_argument('--manifests')
    p.add_argument('--smoke',action='store_true')
    p.add_argument('--certified-shard',type=int,nargs=3,metavar=('M','A','B'))
    args=p.parse_args()
    if args.certified_shard:
        assert args.archive and args.manifests
        emit_certified_shard(args.archive,args.manifests,*args.certified_shard)
        raise SystemExit(0)
    if args.manifests:
        assert args.archive
        emit_manifests(args.archive,args.manifests,args.smoke)
        raise SystemExit(0)
    total=arcs=full=0
    for m in range(8,14):
        n=21-m;count=partial=turns=0
        for w in words(n,m):
            if not canonical(w):continue
            a,b=layout(w);count+=1;partial+=a;turns+=b
        print(m,n,count,partial,turns)
        total+=count;arcs+=partial;full+=turns
    assert (total,arcs,full)==(41158,3815386,432159)
    print('total',total,arcs,full)
