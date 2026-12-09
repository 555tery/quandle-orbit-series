#!/usr/bin/env python3
"""Radius-independent sector obstruction for all six layer profiles.
Only exact integers are used; no individual radial branch-and-bound.
The four inequalities per row are the hypotheses of Sector.capacity.
"""
from math import factorial
import json
T=1000
U=3312
ALPHA=4747784708900813
TAU=62831853071795865
S=10**16
# p, P*1000, L*1000, inner angular cells, outer angular cells
ROWS=[(3,589,1971,1,1),(4,1124,1871,1,2),(5,1340,1590,1,3),
 (6,1774,1987,2,3),(7,2252,1871,2,4),(8,2502,1706,2,5),
 (9,2960,1987,3,5),(10,3379,1871,3,6),(11,3640,1739,3,7),
 (12,4145,1987,4,7),(13,4507,1871,4,8)]
BETA={p:P*(S//T) for p,P,L,a,b in ROWS}
def cell_cert(l,u,P,n):
    d=T*n
    den=factorial(22)*d**22
    poly=sum((-1)**j*(factorial(22)//factorial(2*j))*P**(2*j)*d**(22-2*j)
             for j in range(12))
    num=den-poly
    assert 0<=num and P<=3*d
    assert 2*u*u*num<4*T*T*den
    assert (u-l)**2*den+2*l*u*num<4*T*T*den
def check_rows():
    for p,P,L,a,b in ROWS:
        assert a+b==p-1 and a>0 and b>0 and 0<=L<=U and P>=0
        cell_cert(0,L,P,a)
        cell_cert(L,U,P,b)
def words(k,m):
    if k==1:
        yield (m,)
    else:
        for a in range(m+1):
            for w in words(k-1,m-a):
                yield (a,)+w
def canonical(w):
    return all(w<=v[i:]+v[:i] for v in (w,w[::-1]) for i in range(len(w)))
def weights(w):
    k=len(w);W=[[0]*k for _ in w]
    for i in range(k):
        C=0
        for L in range(1,k):
            C+=w[(i+L-1)%k];j=(i+L)%k
            W[i][j]=max(BETA.get(L+1,0),max(C-1,0)*ALPHA)-(TAU if j<i else 0)
    return W
def reject(w):
    W=weights(w);k=len(w)
    for h in range(k):
        # simultaneous update, exactly the proved Global.relax
        W=[[max(W[i][j],W[i][h]+W[h][j]) for j in range(k)] for i in range(k)]
        if any(W[i][i]>0 for i in range(k)):
            return True
    return False
def main():
    check_rows()
    stats=[]
    for m in range(8,14):
        k=21-m;alln=two=excluded=0
        for w in words(k,m):
            if not canonical(w):continue
            alln+=1
            W=weights(w)
            h=any(W[i][j]+W[j][i]>0 for i in range(k) for j in range(i+1,k))
            two+=h
            excluded+=h or reject(w)
        stats.append(dict(m=m,k=k,classes=alln,two_cycle=two,excluded=excluded,remaining=alln-excluded))
    print(json.dumps(stats,indent=2))
    print("total",sum(x["excluded"] for x in stats))
if __name__=="__main__":main()
