#!/usr/bin/env python3
"""Audit the dependency on the published smaller-packing lower bounds.

Reads the hash-pinned original archive; changes only copies of the
archived source. The 14-disk calculation uses the same projection and
propagation algorithm, with B=3.312 and previously formalized prefix
bounds through 9 disks. This script is not a kernel certificate.
"""
from pathlib import Path
from fractions import Fraction as F
import argparse, hashlib, subprocess, sys, tempfile, zipfile, os
import numpy as np

SHA="30a545595e13c09f9565f4e122ae95cafa2c0888af27759901f5adfaa6aee290"

SAMPLE = """
import numpy as np,sys,time
import propagate_layers as p, propagate_layers_full as f
from pathlib import Path
src=Path(sys.argv[1])
z=np.load('bounds.npz');H,D,a,pm,mo=[z[x] for x in ('H','D','alpha','pair_min','moment')];a=int(a);pm=int(pm)
for m in (8,9,10,11):
 k=21-m
 path=src/(f'batch_{m}_{k}_300000.npz' if m<11 else 'prop_11_10_100000_1_0_0.npz')
 z=np.load(path);cs=z['compositions'];old=z['results'];ix=np.flatnonzero((old[:,2]==0)&(old[:,3]==0))
 ix=ix[np.linspace(0,len(ix)-1,min(128,len(ix)),dtype=int)]
 c=cs[ix];mode=2 if m<11 else 1
 r=f.run(c,H,D,a,628318531,pm,mo,30000,mode);s=p.run(c,H,D,a,628318531,pm,mo,30000,mode)
 ok=lambda v:(v[:,2]==0)&(v[:,3]==0)
 print(m,k,len(c),int(ok(r).sum()),int(ok(s).sum()),int(r[:,0].sum()),int(s[:,0].sum()),int(np.any(r!=s,axis=1).sum()),int((ok(r)&~ok(s)).sum()),flush=True)
"""

N14 = """
import other_layers as s,propagate_layers as p
import numpy as np,math
from fractions import Fraction as F
B=s.B;Q=s.Q;N=s.N;S=s.SCALE
assert B==F(414,125) and Q==F(54448,25875)
assert Q<F('2.3047') and F('3.312')>F('4.2523174751')-4/F('4.2523174751')
H,D,a,pm,mo=s.tables()
assert int(a)==61343792 and 11*int(a)>s.TAU_UP
assert int(pm)==244
# Independent exact degree-38 certificate for the original angle table
from functools import lru_cache
den=math.factorial(38)*S**38
coeff=[(-1)**j*(math.factorial(38)//math.factorial(2*j))*S**(38-2*j) for j in range(20)]
@lru_cache(None)
def pol(x):
 v=coeff[-1]
 for c in coeff[-2::-1]:v=v*x*x+c
 return v
def ok(r,t,x):
 if x<0:return False
 if x==0 or r+t<2:return True
 if r<=0 or t<=0 or F(x,S)>F(314159265358979323846,10**20):return False
 h=r*r+t*t-4;k=2*r*t
 return h.numerator*k.denominator*den<=k.numerator*h.denominator*pol(x)
rs=[Q*i/N for i in range(N+1)]
assert all(ok(r,B,int(x)) for r,x in zip(rs,H))
assert all(ok(r,t,int(D[i,j])) for i,r in enumerate(rs) for j,t in enumerate(rs[i:],i))
assert np.array_equal(D,D.T) and ok(B,B,int(a))
print('all table rows independently certified',flush=True)
np.savez_compressed('bounds14.npz',H=H,D=D,alpha=a,pair_min=pm,moment=mo)
count=nodes=shaves=0
for m in range(7,11):
 k=14-m;cs=s.reps(m,k);v=p.run(cs,H,D,int(a),s.TAU_UP,int(pm),mo,300000,2)
 closed=(v[:,2]==0)&(v[:,3]==0)
 print('profile',m,k,'classes',len(cs),'closed',int(closed.sum()),'nodes',int(v[:,0].sum()),'shaves',int(v[:,6].sum()),'maxnodes',int(v[:,0].max()),flush=True)
 assert np.all(closed)
 np.savez_compressed(f'n14_{m}_{k}.npz',compositions=cs,results=v)
 count+=len(cs);nodes+=int(v[:,0].sum());shaves+=int(v[:,6].sum())
assert (count,nodes,shaves)==(385,3031,3074)
"""

def main():
 p=argparse.ArgumentParser()
 p.add_argument('archive',type=Path);p.add_argument('out',type=Path)
 p.add_argument('--sample',action='store_true')
 a=p.parse_args()
 assert hashlib.sha256(a.archive.read_bytes()).hexdigest()==SHA
 a.out.mkdir(parents=True,exist_ok=True);out=a.out.resolve()
 env=os.environ.copy();env['NUMBA_NUM_THREADS']='4';env['OPENBLAS_NUM_THREADS']='1'
 with tempfile.TemporaryDirectory() as t:
  with zipfile.ZipFile(a.archive) as z:z.extractall(t)
  src=Path(t)/'n21_phase'
  for mode in ('sample','n14'):
   if mode=='sample' and not a.sample:continue
   d=out/mode;d.mkdir(exist_ok=True)
   other=(src/'other_layers.py').read_text();prop=(src/'propagate_layers.py').read_text()
   assert 'for x in LOW_RAD]' in other
   (d/'other_layers_full.py').write_text(other)
   (d/'propagate_layers_full.py').write_text(prop.replace('import other_layers as s','import other_layers_full as s'))
   other=other.replace('for x in LOW_RAD]','for x in LOW_RAD[:9]]')
   if mode=='n14':
    assert "B=F('4.2523174750')" in other
    other=other.replace("B=F('4.2523174750')","B=F('3.312')")
   (d/'other_layers.py').write_text(other)
   (d/'propagate_layers.py').write_text(prop)
   (d/'bounds.npz').write_bytes((src/'bounds.npz').read_bytes())
   (d/'run.py').write_text(SAMPLE if mode=='sample' else N14)
   subprocess.run([sys.executable,'run.py',str(src)],cwd=d,env=env,check=True)
if __name__=='__main__':main()
