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

if __name__=='__main__':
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
