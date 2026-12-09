#!/usr/bin/env python3
"""Export closed coverage forest from pinned N=21 ZIP; verifier must independently check leaves."""
import argparse, hashlib, json, os, sys, tempfile, zipfile, math
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
import numpy as np
from numba import njit
SHA='30a545595e13c09f9565f4e122ae95cafa2c0888af27759901f5adfaa6aee290'
@njit
def positive_cycle(W):
    k=W.shape[0]
    for start in range(k):
        old=np.full(k,-10**18,np.int64); old[start]=0
        pred=np.full((k+1,k),-1,np.int64)
        for t in range(1,k+1):
            new=np.full(k,-10**18,np.int64)
            for i in range(k):
                if old[i]==-10**18: continue
                for j in range(k):
                    v=old[i]+W[i,j]
                    if v>new[j]: new[j]=v; pred[t,j]=i
            if new[start]>0:
                path=np.empty(t+1,np.int64); path[t]=start
                for u in range(t,0,-1): path[u-1]=pred[u,path[u]]
                return path
            old=new
    return np.empty(0,np.int64)
def run(archive,output):
    assert hashlib.sha256(archive.read_bytes()).hexdigest()==SHA
    with tempfile.TemporaryDirectory() as tmp:
        with zipfile.ZipFile(archive) as z: z.extractall(tmp)
        os.chdir(Path(tmp)/'n21_phase/upper_cover'); sys.path.insert(0,os.getcwd())
        import localize as loc
        s=loc.s; B,S,tau=loc.setup(); factor=2**25; grid=s.N*factor
        Q=s.Q; alpha=s.acos_lb(1-2/(B*B)); targets=loc.targets(F(1,10**8))
        tlo=[math.ceil(a*grid/Q) for a,_ in targets]; thi=[math.floor(b*grid/Q) for _,b in targets]
        roots=np.load('unique_core_boxes.npy')*factor
        H={}; D={}
        @lru_cache(None)
        def r(i): return Q*i/grid
        @lru_cache(None)
        def h(i):
            x=r(i); w=s.acos_lb((B*B+x*x-4)/(2*B*x)) if B-x<2 else 0
            H[i]=w; return w
        @lru_cache(None)
        def d(i,j):
            if i>j: return d(j,i)
            x,y=r(i),r(j); w=s.acos_lb((x*x+y*y-4)/(2*x*y)); D[i,j]=w; return w
        arc=[[0]*7 for _ in range(7)]
        for i in range(7):
            C=0
            for l in range(1,7):
                j=(i+l)%7; C+=1 if (i+l-1)%7==0 else 2
                arc[i][j]=(C-1)*alpha
        trace=[]; counts=dict(split=0,cycle=0,wall=0,inside=0)
        def visit(lo,hi):
            if all(lo[i]>=tlo[i] and hi[i]<=thi[i] for i in range(7)):
                trace.append([0]); counts['inside']+=1; return
            hh=[h(x) for x in lo]; i=max(range(7),key=lambda j:hh[j])
            if 2*hh[i]+12*alpha>tau:
                trace.append([1,i]); counts['wall']+=1; return
            W=np.zeros((7,7),np.int64)
            for i in range(7):
                for j in range(i+1,7):
                    v=min(d(lo[i],lo[j]),d(lo[i],hi[j]),d(hi[i],lo[j]),d(hi[i],hi[j]))
                    x=hh[i]+hh[j]; W[i,j]=max(v,x+arc[i][j]); W[j,i]=max(v,x+arc[j][i])-tau
            p=np.array([0,1,2,3,4,5,6,0],np.int64)
            if sum(int(W[a,b]) for a,b in zip(p,p[1:]))<=0:
                p=positive_cycle(W) if not s.close(W.copy()) else np.empty(0,np.int64)
            if len(p):
                assert p[0]==p[-1] and sum(int(W[a,b]) for a,b in zip(p,p[1:]))>0
                trace.append([2,*map(int,p)]); counts['cycle']+=1; return
            assert s.close(W.copy()), (lo,hi)
            i=max(range(7),key=lambda j:hi[j]-lo[j]); assert hi[i]-lo[i]>1
            mid=(lo[i]+hi[i])//2; u=list(hi); l=list(lo); u[i]=l[i]=mid
            trace.append([3,i,mid]); counts['split']+=1
            visit(lo,tuple(u)); visit(tuple(l),hi)
        for z in roots: visit(tuple(map(int,z[0])),tuple(map(int,z[1])))
        assert len(trace)==407302 and counts['inside']==596
        result=dict(sha256=SHA,B=str(B),Q=str(Q),S=S,tau=tau,grid=grid,alpha=alpha,roots=roots.tolist(),target=[tlo,thi],counts=counts,H=sorted(H.items()),D=[(i,j,w) for (i,j),w in sorted(D.items())],trace=trace)
        output.write_text(json.dumps(result,separators=(',',':'))+'\n')
        print(counts,'nodes',len(trace),'bytes',output.stat().st_size,'H',len(H),'D',len(D),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser(); p.add_argument('archive',type=Path); p.add_argument('output',type=Path); a=p.parse_args(); run(a.archive.resolve(),a.output.resolve())
