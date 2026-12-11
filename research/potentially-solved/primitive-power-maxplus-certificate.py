"""Exact finite certificate for primitive-power support growth.
Python 3 standard library only. No random search, floating point or unbounded enumeration.
"""
from itertools import product

def verify(d,L,t0,period,gain,target,base_score):
    states=list(product(range(d),repeat=3))
    # d=5,7: Phi_d=1+z+...+z^(d-1); d=9: Phi_9=1+z^3+z^6.
    assert d in (5,7,9)
    assert all(sum(L[l][r] for l in range(d))==0 for r in range(len(L[0])))
    assert gain>0
    def v(j,l):
        return sum(int((l+s)%d==1)-int((l+s)%d==d-2) for s in range(j))
    def val(l,k):
        k%=d
        if d==9:
            return L[l][k] if k<6 else -L[l][k-6]-L[l][k-3]
        return L[l][k] if k<d-1 else -sum(L[l])
    def weight(a,b,c,i,j):
        return sum(v(j,(l+b)%d)*val(l,(a+i)*l+c+b*i) for l in range(d))
    E={q:[(((a+i)%d,(b+j)%d,(c+b*i)%d),weight(a,b,c,i,j))
          for i,j in product(range(d),repeat=2)] for q in states for a,b,c in [q]}
    D={(0,j,0):(weight(0,0,0,0,j),1) for j in range(d)}
    hist=[D]
    for t in range(t0+period):
        nxt={}
        for q,(s,n) in D.items():
            for r,w in E[q]:
                x=s+w
                if r not in nxt or x>nxt[r][0]: nxt[r]=(x,n)
                elif x==nxt[r][0]: nxt[r]=(x,min(2,nxt[r][1]+n))
        D=nxt;hist.append(D)
    assert len(hist[t0])==d**3
    assert hist[t0+period]=={q:(s+gain,n) for q,(s,n) in hist[t0].items()}
    assert hist[t0][target]==(base_score,1)
    assert all(h.get(target,(-10**30,0))[0]<base_score for h in hist[:t0])
    assert all(h[target][0]<base_score+gain for h in hist[t0:t0+period])
    print(d, 'verified',len(E),sum(map(len,E.values())), 'target weights', [h.get(target) for h in hist[t0:t0+period+1]])

if __name__=='__main__':
    verify(5,[[14,6,0,-9],[-8,-19,-17,-20],[-13,13,6,17],[0,4,19,9],[7,-4,-8,3]],14,4,251,(2,1,2),915)
    verify(7,[[-1,0,10,18,-19,-15],[13,18,-10,-8,15,-3],[-9,13,-10,-4,6,2],[-17,-19,15,10,14,2],[13,-7,-2,12,-15,-8],[-15,-2,20,-15,-5,-4],[16,-3,-23,-13,4,26]],27,9,480,(0,3,0),1487)
    verify(9,[[14,6,0,-9,-8,-19],[-17,-20,-13,13,6,17],[0,4,19,9,5,2],[2,18,-9,13,7,-20],[-4,15,2,-19,11,9],[14,-13,-17,15,-20,2],[-17,-8,-1,-3,-4,-19],[-20,-15,-20,7,1,6],[28,13,39,-26,2,22]],6,2,186,(5,0,4),588)
