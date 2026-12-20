from itertools import product

def linear(p, n):
    vs = list(product(range(p), repeat=n))
    for cols in product(vs[1:], repeat=n):
        ans = tuple(vs.index(tuple(sum(v[j]*cols[j][i] for j in range(n))%p
                                   for i in range(n))) for v in vs)
        if len(set(ans))==len(vs):
            yield ans

def mul(a,b):
    return tuple(a[i] for i in b)

def closure(gens, ident):
    seen={ident}
    q=[ident]
    for x in q:
        for g in gens:
            y=mul(x,g)
            if y not in seen:
                seen.add(y)
                q.append(y)
    return frozenset(seen)

def subgroup_verification(p,n,expected):
    a=tuple(linear(p,n))
    ident=tuple(range(p**n))
    visited={frozenset([ident])}
    q=[(frozenset([ident]),())]
    for h,gs in q:
        uncovered=set(a)-h
        while uncovered:
            g=next(iter(uncovered))
            uncovered.difference_update(mul(g,k) for k in h)
            hh=closure((*gs,g),ident)
            if hh not in visited:
                visited.add(hh)
                q.append((hh,(*gs,g)))
    subsets=[tuple(i for i in range(1,p**n) if m & (1<<(i-1)))
             for m in range(1<<(p**n-1))]
    def good(h):
        return any(not any(g!=ident and all(g[i] in s for i in s)
                           for g in h) for s in subsets if len(s)>0) or len(h)==1
    bad=[h for h in visited if not good(h)]
    assert (len(visited),sorted(map(len,bad))) == expected
    if (p,n)==(2,3):
        vs=list(product(range(p),repeat=n))
        planes=[frozenset(i for i,v in enumerate(vs) if sum(x*y for x,y in zip(v,w))%2==0)
                for w in vs[1:]]
        pars={frozenset(g for g in a if g[i]==i) for i in range(1,8)}
        pars.update(frozenset(g for g in a if {g[i] for i in s}==s) for s in planes)
        assert set(bad)==pars|{frozenset(a)}
    print(f'GL({n},{p}): {len(visited)} subgroups; bad orders {sorted(map(len,bad))}')

def bin_linear(n):
    cols=[((),(0,))]
    for _ in range(n):
        cols=[(cs+(v,),sp+tuple(v^x for x in sp))
              for cs,sp in cols for v in range(1,1<<n) if v not in sp]
    return [sp for _,sp in cols]

def stab(g,s):
    return {g[i] for i in s}==set(s)

def block_certificate(p,blocks,markers,expected):
    n=sum(blocks)
    vs=list(product(range(p),repeat=n))
    ms={vs.index(tuple((x>>i)&1 for i in range(n))) for x in markers}
    sets=[]
    k=0
    for b in blocks:
        sets.append(frozenset(j for j,v in enumerate(vs) if not any(v[:k]+v[k+b:])))
        k+=b
    allg=bin_linear(n) if p==2 else linear(p,n)
    if p==2:
        # In bin_linear basis vector e_i is encoded by 1<<i.
        ms=set(markers)
        sets=[]
        k=0
        for b in blocks:
            sets.append(frozenset(i<<k for i in range(1<<b)))
            k+=b
    g=[g for g in allg if {frozenset(g[i] for i in s) for s in sets}==set(sets)]
    assert len(g)==expected
    assert [f for f in g if stab(f,ms)]==[tuple(range(p**n))]
    print(f'block case {p}, {blocks}: group order {len(g)}, marker stabilizer 1')

for k in [
    (2,(1,1),(2,),2),(2,(1,1,1),(4,6),6),(2,(1,2),(2,5),6),
    (2,(1,1,1,1),(8,12,2),24),(2,(1,1,2),(4,10),12),
    (2,(1,3),(8,2,9,5),168),(2,(2,2),(8,4,10,1),72),(3,(1,1),(2,3),8)
]:
    block_certificate(*k)

for p,n,a in [(2,2,(6,[6])),(3,2,(55,[48])),(2,3,(179,[24]*14+[168]))]:
    subgroup_verification(p,n,a)

g4=bin_linear(4)
assert len(g4)==20160
for left,right,s,k in [
    ({1},{2},{4,5,6,8},96),
    ({1},{2,4,6},{3,4,8},48),
    ({1},{2,4,6,8,10,12,14},{2,3,5,8},168),
    ({1,2,3},{4,8,12},{2,5,8},36),
    ({1,2,3},{1,4,5,8,9,12,13},{2,6,8},48),
    ({1,2,3,4,5,6,7},{1,2,3,8,9,10,11},{2,5,8,12},96),
    ({1,2,3},set(),{1,4,6,8,9,12},576)
]:
    h=[g for g in g4 if stab(g,left) and stab(g,right)]
    assert len(h)==k and [g for g in h if stab(g,s)]==[tuple(range(16))]
    print(f'GL(4,2) subspace stabilizer {k}; marker stabilizer 1')
