import hashlib, json, sys
from pathlib import Path
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise RuntimeError("Run without -O")
data = Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(data).hexdigest() == 'c6f163107d344b848ebbf7982e4660ebced159740a1465d9be2e7cd2c1c97f9c'
d = json.loads(data)
n, S = 45, int(d['scale'])
x = [F(v)/S for v in d['x']]
M = [[F(v)/S for v in row] for row in d['M']]
edges, wall = [tuple(a) for a in d['edges']], d['boundary']
assert len(x) == len(M) == n and all(len(row) == n for row in M)
assert len(edges) == len(set(edges)) == 33 and all(0 <= j < i < 23 for i, j in edges)
assert len(wall) == len(set(wall)) == 12 and all(0 < i < 23 for i in wall)
assert d['anchor'] == 0

def xy(i):
    return (2*i-2, 2*i-1) if i else (44, None)

def pair(i, j):
    Q = {}
    for a, b in zip(xy(i), xy(j)):
        u = [(k,s) for k,s in ((a,1),(b,-1)) if k is not None]
        for (k,c), (l,e) in product(u, repeat=2):
            Q[k,l] = Q.get((k,l), 0) + c*e
    return Q, -4

def boundary(i):
    a,b = xy(i)
    return {(44,44):1, (a,a):-1, (b,b):-1}, 0

def polynomial(q):
    Q,c = q
    v = c + sum(u*x[i]*x[j] for (i,j),u in Q.items())
    grad = [F(0)]*n
    for (i,j),u in Q.items():
        grad[i] += 2*u*x[j]
    return v, grad, sum(abs(u) for u in Q.values())

def norm(A):
    return max(sum(map(abs,row)) for row in A)

p = [polynomial(pair(i,j)) for i,j in edges] + [polynomial(boundary(i)) for i in wall]
J = [a[1] for a in p]
r = F(1,10**90)
err = norm([[(i==j)-sum(M[i][k]*J[k][j] for k in range(n)) for j in range(n)] for i in range(n)])
q = err + norm(M)*2*max(a[2] for a in p)*r
res = max(abs(sum(M[i][j]*p[j][0] for j in range(n))) for i in range(n))
assert 0 <= err <= q < 1 and res + q*r < r and x[-1] > r

def lower(q):
    v, grad, coeffnorm = polynomial(q)
    return v-sum(map(abs,grad))*r-coeffnorm*r*r

gap_pairs = min(lower(pair(i,j)) for i in range(23) for j in range(i) if (i,j) not in edges)
gap_walls = min(lower(boundary(i)) for i in range(1,23) if i not in wall)
assert gap_pairs > F('0.451') and gap_walls > F('10.068')
Rlo,Rhi = 1+x[-1]-r,1+x[-1]+r
assert Rlo == F('5.54520422257485826852338368759715420092797290484433574686697177377767483658263356280715232338154')
assert Rhi == F('5.54520422257485826852338368759715420092797290484433574686697177377767483658263356280715232538154')
assert F('0.1803360092544365003492521932518838053584277589379404765079559806982428351539270274922024662011') < 1/Rhi
assert 1/Rlo < F('0.1803360092544365003492521932518838053584277589379404765079559806982428351539270274922024662663')
print('PASS exact locally unique root, feasible packing, strict 90-digit R interval and reciprocal bracket')
print('Diagnostic contraction, residual, inactive gaps:', *(float(v) for v in (q,res,gap_pairs,gap_walls)))

from math import ceil
h,T = (F(7,200)+r)/2,10**45
E=[]
for i,(Q,_) in enumerate([pair(a,b) for a,b in edges]+[boundary(a) for a in wall]):
    row=[]
    for j in range(n):
        c=[F(0)]*n
        for (k,l),v in Q.items():
            c[k]+=2*v*M[l][j]
        bound=abs((i==j)-sum(c[k]*x[k] for k in range(n)))+h*sum(map(abs,c))
        row.append(ceil(T*bound))
    E.append(row)
w=M[-1]
W=[ceil(T*v) for v in w]
Z=[0]*n
for k in range(1000):
    H=[sum((W[i]+Z[i])*E[i][j] for i in range(n)) for j in range(n)]
    if all(v<=T*z for v,z in zip(H,Z)):
        break
    Z=[(1001*v+1000*T-1)//(1000*T) for v in H]
else:
    raise AssertionError('no row-majorant certificate')
assert all(0<F(z,T)<v for z,v in zip(Z,w))
print('PASS exact weighted Neumann bound on the 7/200 box')
