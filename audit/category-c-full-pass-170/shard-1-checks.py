"""Independent finite sanity checks, not proofs of general statements."""
from itertools import product, permutations
from collections import Counter
# Q36: beta_j rows, ordinary composition
B = [[int(a)-1 for a in row] for row in "123645 123564 213546 214635 216453 215364".split()]
assert all(sorted(b) == list(range(6)) for b in B)
assert sorted(B[i][i] for i in range(6)) == list(range(6))
assert all(B[B[i][j]][B[i][k]] == B[B[j][i]][B[j][k]] for i,j,k in product(range(6),repeat=3))
a=3; b=B[a][B[a][a]]; assert b==4
o=[a]; 
for _ in range(3): o.append(B[a][o[-1]])
assert set(o)==set([2,3,4,5]) and B[a][o[-1]]==a
assert B[b][a]==a and B[b][2]!=2
print("Q-36: 36 identities, orbit", [x+1 for x in o])
# G-78: k=4 J, degree-3 products, all full factors, not just leading terms
basis=[(1,0),(0,1),(2,0),(1,1),(0,2),(3,0),(2,1),(1,2),(4,0)]
def mult(u,v):
    z=0
    for i,(a,b) in enumerate(basis):
        if not (u>>i)&1: continue
        for j,(c,d) in enumerate(basis):
            if (v>>j)&1 and (a+c,b+d) in basis:
                z ^= 1<<basis.index((a+c,b+d))
    return z
P={mult(i,j) for i in range(512) for j in range(i+1)}
T={mult(p,j) for p in P for j in range(512)}
assert set(range(0,512,32))-T == {384} and len({t%256 for t in T})==8
print("G-78: products of 2 and 3",len(P),len(T),"missing (xy^2+x^4)")
# G-114: unit subgroup of F2<x,y>/(length>=4)
alphabet=[''.join(t) for d in range(4) for t in product('xy',repeat=d)]
def mul(u,v):
    z=0
    while u:
        a=alphabet[(u&-u).bit_length()-1];u&=u-1
        w=v
        while w:
            b=alphabet[(w&-w).bit_length()-1];w&=w-1
            if len(a+b)<4:z ^= 1<<alphabet.index(a+b)
    return z
g=[1]; x,y=3,5
for a in g:
    for b in [x,y]:
        z=mul(a,b)
        if z not in g:g.append(z)
D=set();hist=Counter()
prod={(a,b):mul(a,b) for a,b in product(g,repeat=2)}
inv={a:next(b for b in g if prod[a,b]==1) for a in g}
for a in g:
    d={prod[inv[prod[b,a]],prod[a,b]] for b in g}
    assert all(prod[b,c] in d for b,c in product(d,repeat=2))
    hist[len(d)]+=1;D|=d
assert all(prod[b,c] in D for b,c in product(D,repeat=2))
assert all(prod[b,b]==1 for b in D)
assert (len(g),len(D))==(128,8)
assert all(prod[prod[b,b],prod[b,b]] in D for b in [x,y])
print("G-114: |P|,|P'|",len(g),len(D),"class-size counts",dict(sorted(hist.items())))

