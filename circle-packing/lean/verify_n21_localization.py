"""Independent exact replay of the exported trace, no source-search imports."""
import json, sys, math, hashlib
from fractions import Fraction as F
from pathlib import Path
z=json.loads(Path(sys.argv[1]).read_text()); B=F(z['B']); Q=F(z['Q']); S=z['S']; grid=z['grid']; tau=z['tau']; alpha=z['alpha']; H=dict(z['H']); D={(i,j):w for i,j,w in z['D']}; pi_lo=F('3.14159265358979323846'); pi_hi=F('3.14159265358979323847')
assert Q==B-4/B and tau>=2*pi_hi*S
fac=[math.factorial(2*j) for j in range(20)]
def cos_lb(w):
    a=F(w,S); x=a*a; p=F(-1,fac[-1])
    for k in range(18,-1,-1): p=p*x+F((-1)**k,fac[k])
    return p
def check_angle(w,c):
    assert 0<=F(w,S)<=pi_lo
    if w: assert c<=cos_lb(w)
def r(i):return Q*i/grid
def c(x,y):return (x*x+y*y-4)/(2*x*y)
check_angle(alpha,c(B,B))
for i,w in H.items():
    x=r(i); assert x>0 and x*x<=B*B-4
    if B-x>=2: assert w==0
    else: check_angle(w,c(B,x))
for (i,j),w in D.items():
    x,y=r(i),r(j); assert x>0 and y>0
    if x+y>=2:check_angle(w,c(x,y))
arc=[[0]*7 for _ in range(7)]
for i in range(7):
    C=0
    for l in range(1,7):
        j=(i+l)%7; C+=1 if (i+l-1)%7==0 else 2; arc[i][j]=(C-1)*alpha
def d(i,j):return D[min(i,j),max(i,j)]
def w(lo,hi,i,j):
    assert i!=j
    pair=min(d(a,b) for a in (lo[i],hi[i]) for b in (lo[j],hi[j]))
    return max(pair,H[lo[i]]+H[lo[j]]+arc[i][j])-(tau if j<i else 0)
T=iter(z['trace']); count=dict(split=0,cycle=0,wall=0,inside=0); target=z['target']
def visit(lo,hi):
    assert all(a<=b for a,b in zip(lo,hi)); t=next(T); typ=t[0]
    if typ==0:
        assert all(a<=b<=c<=d for a,b,c,d in zip(target[0],lo,hi,target[1]));count['inside']+=1
    elif typ==1:
        assert 2*H[lo[t[1]]]+12*alpha>tau;count['wall']+=1
    elif typ==2:
        p=t[1:]; assert p[0]==p[-1] and all(0<=i<7 for i in p)
        assert sum(w(lo,hi,i,j) for i,j in zip(p,p[1:]))>0;count['cycle']+=1
    elif typ==3:
        i,m=t[1:];assert lo[i]<m<hi[i];u=list(hi);l=list(lo);u[i]=l[i]=m;count['split']+=1;visit(lo,u);visit(l,hi)
    else: raise ValueError(t)
for lo,hi in z['roots']:visit(lo,hi)
assert next(T,None) is None and count==z['counts']
print('Independent exact rational and integer verification passed:',count,'H',len(H),'D',len(D),'sha256',hashlib.sha256(Path(sys.argv[1]).read_bytes()).hexdigest())
