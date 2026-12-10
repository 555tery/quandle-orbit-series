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

if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser()
    p.add_argument('--archive')
    p.add_argument('--manifests')
    p.add_argument('--smoke',action='store_true')
    args=p.parse_args()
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
