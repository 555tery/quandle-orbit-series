"""Independent standard-library replay of the frozen N=21 local certificate.
Requires the public archive with the exact SHA-256 below. Run with assertions enabled:
    python3 -B verify_n21_local_frozen.py n21_exact_optimum_candidate_issue113.zip

Checks local root existence, exact feasibility, local optimality, and the
isolating interval; does not verify the global search or localization.
AI-assisted audit, 2026-12-28.
"""
import hashlib, io, json, sys, zipfile
from fractions import Fraction as F
from pathlib import Path

if sys.flags.optimize:
    raise RuntimeError('Run with Python assertions enabled.')

raw = Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(raw).hexdigest() == '30a545595e13c09f9565f4e122ae95cafa2c0888af27759901f5adfaa6aee290'
z = zipfile.ZipFile(io.BytesIO(raw))
def get(name):
    return json.loads(z.read('n21_phase/' + name))

d, u, a = (get(s) for s in ('local_exact_data.json', 'upper_certificate.json', 'local_exact.json'))
x = list(map(F, d['x']))
M = [list(map(F, row)) for row in d['M']]
r, eps = F(d['root_eps']), F(d['local_eps'])
n = 37
assert len(x) == len(M) == n and all(len(row) == n for row in M)
assert r == F('1e-18') and eps == F('1e-5')
pids = [(2*i, 2*i+1) for i in range(7)] + [(36, None)] + [(14+2*i,15+2*i) for i in range(11)]
edges = [(0,1),(0,6),(1,2),(2,3),(3,4),(4,5),(5,6),(0,9),(1,11),(2,12),(2,13),(3,14),(4,16),(5,18),(6,7)] + [(i,i+1) for i in range(7,18)]
assert len(edges) == len(set(edges)) == 26
points = [(x[i], x[j] if j is not None else F(0)) for i,j in pids]
nominal = [[F(v,u['denominator']) for v in p] for p in u['coordinates']]
assert points == list(map(tuple,nominal[:19]))
assert [tuple(e) for e in u['contacts_inner']] + [(i,j+7) for i,j in u['contacts_outer']] == edges[:15]

H, const = [], []
for i,j in edges:
    hh = [[0]*n for _ in range(n)]
    for k,l in zip(pids[i],pids[j]):
        if k is not None: hh[k][k] += 2
        if l is not None: hh[l][l] += 2
        if k is not None and l is not None:
            hh[k][l] -= 2
            hh[l][k] -= 2
    H.append(hh)
    const.append(-4)
for i in range(8,19):
    hh = [[0]*n for _ in range(n)]
    k,l = pids[i]
    hh[k][k] = hh[l][l] = 2
    hh[36][36] = -2
    H.append(hh)
    const.append(0)
assert len(H) == n
sparse = [[[(k,c) for k,c in enumerate(row) if c] for row in hh] for hh in H]
def jac(v): return [[sum(c*v[k] for k,c in row) for row in hh] for hh in sparse]
def fun(v): return [sum(a*b for a,b in zip(v,row))/2+c for row,c in zip(jac(v),const)]
def mat(A,B): return [[sum(a*b for a,b in zip(row,col)) for col in zip(*B)] for row in A]
def mv(A,v): return [sum(a*b for a,b in zip(row,v)) for row in A]
def tinf(v): return max(map(abs,v))
def norm(A): return max(sum(map(abs,row)) for row in A)
def Ierr(A): return norm([[v-int(i==k) for k,v in enumerate(row)] for i,row in enumerate(A)])
L = max(sum(abs(e) for row in hh for e in row) for hh in H)
assert L == 16
J = jac(x)
ml, el, er = norm(M), Ierr(mat(M,J)), Ierr(mat(J,M))
res = tinf(mv(M,fun(x)))
eta = el + ml*L*r
assert ml<F('4.772') and el<F('9e-13') and er<F('1.15e-12') and res<F('4.24e-19')
assert eta<1 and res+eta*r<r
delta = er + ml*L*eps
w = M[-1]
rowerr = sum(map(abs,w))*delta/(1-delta)
wm = min(w[:26])
assert delta<F('0.000764') and wm>F('0.003358') and rowerr<F('0.000482')
print('local:', {k:float(v) for k,v in dict(ml=ml,el=el,er=er,res=res,eta=eta,delta=delta,rowerr=rowerr,wm=wm).items()})

du = list(map(F,a['direction']))
assert sum(v*v for v in du)==1
t = nominal[19][1]/(x[36]+nominal[19][0])
assert du == [(1-t*t)/(1+t*t), 2*t/(1+t*t)]
points += [tuple(x[-1]*v for v in du), (F(0),F(0))]
gaps = [(sum(max(F(0),abs(A-B)-2*r)**2 for A,B in zip(points[i],points[k]))-4,(i,k)) for i in range(21) for k in range(i+1,21) if (i,k) not in set(edges)]
assert len(gaps)==184
g = min(gaps)
assert g[0]>F('.694')
assert x[-1]-r>0 and all(sum((abs(c)+r)**2 for c in p)<(x[-1]-r)**2 for p in points[:7])
print('inactive squared gap:',float(g[0]),g[1],'; all seven core inside; direction unit exactly.')

rp = get('refined_root.json')
xx, rr = list(map(F,rp['center'])), F(rp['rho'])
assert rr==F('1e-48') and tinf([v-w for v,w in zip(xx,x)])+rr<r
res = tinf(mv(M,fun(xx)))
refeta = Ierr(mat(M,jac(xx)))+ml*L*rr
assert refeta<1 and res+refeta*rr<rr
lo, hi = xx[-1]+1-rr, xx[-1]+1+rr
assert lo==F(rp['radius_lower']) and hi==F(rp['radius_upper'])
assert lo==F('5.25231747501024229154603216808305164184790306156466939657243741739')
assert hi==F('5.25231747501024229154603216808305164184790306156666939657243741739')
assert F('5.2523174750')<lo<hi<F('5.2523174751')
assert F('0.1903921468490535119688089730573394246880386643636452') < 1/hi < 1/lo < F('0.1903921468490535119688089730573394246880386643637178')
print('refined:',float(res),float(refeta),'; exact interval endpoints and reciprocal checked')
