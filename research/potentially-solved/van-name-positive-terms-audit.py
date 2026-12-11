"""Exact bounded test for Van Name #320022; no general proof is inferred."""
from itertools import product
from functools import lru_cache

def mul(*ws):
    z=[]
    for w in ws:
        for a in w:
            if z and z[-1]==-a:
                z.pop()
            else:
                z.append(a)
    return tuple(z)

def inv(w):
    return tuple(-a for a in w[::-1])

class Model:
    def __init__(self,n):
        self.n=n
        self.f={}
        self.b={}
        self.d={}
    def fresh(self):
        self.n+=1
        return self.n
    def add(self,r,c,v):
        assert (r,c) not in self.f and (r,v) not in self.b
        self.f[r,c]=v
        self.b[r,v]=c
        if v==r:
            assert c not in self.d
            self.d[c]=r
    def act1(self,r,c):
        if r>0:
            if (r,c) not in self.f:
                self.add(r,c,self.fresh())
            return self.f[r,c]
        if (-r,c) not in self.b:
            self.add(-r,self.fresh(),c)
        return self.b[-r,c]
    def dinv(self,c):
        if c not in self.d:
            r=self.fresh()
            self.add(r,c,r)
        return self.d[c]
    @lru_cache(None)
    def act(self,w,s):
        sign=1 if s>0 else -1
        s=abs(s)
        for r in reversed(w):
            s=self.act1(r,s)
        return sign*s
    @lru_cache(None)
    def cocinv(self,v):
        w=()
        for s in v:
            t=self.act(inv(w),abs(s))
            w=mul(w,(t if s>0 else -self.dinv(t),))
        return w
    def p(self,a):
        s,w=a
        return mul(inv(w),(s,),w)
    def lam(self,c,a):
        s,w=a
        return self.act(c,s),tuple(self.act(c,t) for t in w)
    @lru_cache(None)
    def ev(self,t):
        if isinstance(t,int):
            return (t,())
        op,l,r=t
        a,b=self.ev(l),self.ev(r)
        u=self.lam(self.cocinv(self.p(a)),b)
        if op==0:
            return u
        v=(a[0],mul(a[1],self.p(u)))
        return self.lam(inv(self.cocinv(self.p(u))),v)

def finites(n):
    for vals in product(range(n),repeat=2*n*n):
        f=vals[:n*n]
        g=vals[n*n:]
        ok=True
        for x,y,z in product(range(n),repeat=3):
            u,v=f[x*n+y],g[x*n+y]
            c,d=f[v*n+z],g[v*n+z]
            L=(f[u*n+c],g[u*n+c],d)
            u,v=f[y*n+z],g[y*n+z]
            c,d=f[x*n+u],g[x*n+u]
            R=(c,f[d*n+v],g[d*n+v])
            if L!=R:
                ok=False
                break
        if ok:
            yield f,g

def run(nvar,N,models):
    M=Model(nvar)
    @lru_cache(None)
    def ts(n):
        if n==1:
            return tuple(range(1,nvar+1))
        return tuple((o,l,r) for i in range(1,n)
                     for l in ts(i) for r in ts(n-i) for o in range(2))
    inputs=list(product(range(2),repeat=nvar))
    @lru_cache(None)
    def sig(t):
        if isinstance(t,int):
            return tuple(x[t-1] for f,g in models for x in inputs)
        o,l,r=t
        a,b=sig(l),sig(r)
        out=[]
        for j,((f,g),x) in enumerate(product(models,inputs)):
            out.append((f,g)[o][2*a[j]+b[j]])
        return tuple(out)
    seen={}
    coll=0
    total=0
    for n in range(1,N+1):
        for t in ts(n):
            total+=1
            v=M.ev(t)
            if v in seen:
                coll+=1
                if sig(t)!=sig(seen[v]):
                    print('COUNTER',nvar,n,seen[v],t,flush=True)
                    return
            else:
                seen[v]=t
        print(nvar,n,total,'collisions',coll,'table',M.n,flush=True)

if __name__=='__main__':
    models=list(finites(2))
    print('models',len(models))
    run(1,7,models)
    run(2,5,models)
