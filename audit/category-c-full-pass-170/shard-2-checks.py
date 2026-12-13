from itertools import product,combinations
from math import comb
# F2 ranks, generate all translated rows explicitly (not recursive orbit closure).
def fourth(b):
    B=4**b
    A=list(product(range(4),repeat=b))
    def add(a,d): return tuple((x+y)%4 for x,y in zip(a,d))
    refs={a:i for i,a in enumerate(A)}
    shift=[[refs[add(a,d)] for a in A] for d in A]
    basis={}
    def push(v):
        while v:
            k=v.bit_length()
            if k not in basis: basis[k]=v;break
            v ^=basis[k]
    axes=[refs[tuple(int(j==i) for j in range(b))] for i in range(b)]
    squares=[[(i,0),(j,axes[i]),(i,axes[j]),(j,0)] for i,j in combinations(range(b),2)]
    for di,d in enumerate(A):
        w=[];v=0
        for i,k in enumerate(d):
            for _ in range(k):
                w.append((i,v));v=shift[axes[i]][v]
        # norm is invariant by d and vanishes if 2d=0
        if not shift[di][di]:continue
        for a in range(B):
            orbit=[a]
            for _ in range(3): orbit.append(shift[di][orbit[-1]])
            if a!=min(orbit):continue
            for z in [w]+squares:
                t=0
                for i,u in z:
                    for m in orbit:t^=1<<(B*i+shift[m][u])
                push(t)
    h=b*B-len(basis)-B+1
    print('C24',b,len(basis),h,2*b+h+comb(b,2))
for r in [2,3,4]:fourth(r)
# C27: normalized q-depth generators binomial vectors of powers of paths and squares.
def smith(k,h,c):
    q,n,d=2**h,2**k,2**(k-h)
    basis={}
    def push(v):
        while v:
            t=v.bit_length()
            if t not in basis:basis[t]=v;break
            v^=basis[t]
    def pack(a,b):
        return 2*c*a+b
    def mult(v,w):
        t={}
        for (i,j),x in v.items():
            for (r,s),y in w.items():
                if i+j+r+s<c:t[i+r,j+s]=t.get((i+r,j+s),0)+x*y
        return t
    def bits(v):
        return sum(1<<pack(i,j) for (i,j),x in v.items() if x%2)
    for a,b in product(range(q*2),repeat=2):
        N={(i,j):sum(comb(a*t,i)*comb(b*t,j) for t in range(n)) for i in range(c) for j in range(c-i)}
        assert all(x%d==0 for x in N.values())
        N={u:x//d%2 for u,x in N.items() if x//d%2}
        W1={(i,0):comb(a,i+1) for i in range(c)}
        W2={(i,j):comb(a,i)*comb(b,j+1) for i in range(c) for j in range(c-i)}
        sh=2*c*c
        push((bits(mult(W1,N))<<(2+sh)) ^ (bits(mult(W2,N))<<2) ^ (a%2) ^ ((b%2)<<1))
        for i in range(c):
            for j in range(c-i):
                push((bits(mult({(i,j+1):1},N))<<(2+sh)) ^ (bits(mult({(i+1,j):1},N))<<2))
    return len(basis)
for h in (1,2):
    for c in range(2**h,2**(h+1)):
        print('C27',h,c,[smith(k,h,c) for k in range(h,h+3)])
# C179: all cosets of A P(x), canonicalize by left multiplication, mod two fixed subspace vectors.
def test179():
    E=[(-1,)*4]+[tuple(int(i==j) for j in range(4)) for i in range(4)]
    def prod(x,y):
        a,b=x;c,d=y
        return tuple((i+j)%5 for i,j in zip(a,c)),tuple((u+v+3*(a[i]*c[j]-a[j]*c[i]))%5 for (u,v),(i,j) in zip(zip(b,d),combinations(range(4),2)))
    def single(i,a):return (tuple(a*u%5 for u in E[i]),(0,)*6)
    def coset(x):
        z=single(0,0)
        for i,v in enumerate(x,1):z=prod(z,single(i%5,v))
        u,w=prod(single(0,z[0][0]),z)
        return u,tuple((w[i]-w[j])%5 for i,j in [(0,2),(0,5),(1,3),(1,4)])
    all5={}
    for x in product(range(5),repeat=5):
        h=coset(x);all5[h]=all5.get(h,0)+1
    safe=[x for x in product(range(5),repeat=5) if all(u!=v for u,v in zip(x,x[1:]))]
    assert all(all5[coset(x)]==1 for x in safe)
    print('C179',len(safe),'isolated 5-blocks')
test179()

# C150: degree-eight polarisation rows, independently assembled via all 8-bit words and 5 nonempty consecutive factors plus contexts.
def swap():
    A={}
    for i in range(256):
        w=f'{i:08b}'
        for a,b,c,d,e,g in combinations(range(9),6):
            key=(w[:a],tuple(sorted((w[a:b],w[b:c],w[c:d],w[d:e],w[e:g]))),w[g:])
            if key not in A:A[key]=[0]*256
            A[key][i]+=1
    B={}
    def red(v):
        for i in sorted(B):
            if v[i]:
                t=v[i]
                v=[(a-t*b)%5 for a,b in zip(v,B[i])]
        return v
    for v in A.values():
        u=red(v)
        k=next((i for i,t in enumerate(u) if t),None)
        if k!=None:B[k]=[(x*pow(u[k],-1,5))%5 for x in u]
    def bracket(u):
        v=[0,1]
        for s in u[1:]:
            a=int(s=='b')
            w=[0]*(2*len(v))
            for i,t in enumerate(v):
                w[2*i+a]+=t;w[a*len(v)+i]-=t
            v=[x%5 for x in w]
        return v
    v=bracket('babbaaba');w=bracket('babbabaa')
    x=red(v);y=red(w)
    d={tuple((i*a+j*b)%5 for a,b in zip(x,y)):(i,j) for i,j in product(range(5),repeat=2)}
    print('C150',len(A),len(B),len(d),d[tuple(red(v[::-1]))],d[tuple(red(w[::-1]))])
    assert len(B)==152 and len(d)==25
    assert (d[tuple(red(v[::-1]))],d[tuple(red(w[::-1]))])==((3,4),(3,2))
swap()

# C163,164. Prefix-first Todd-Coxeter check reconstructed from #79 69 and 70.
def cosets(small):
    alphabet=tuple(range(1,6))+tuple(range(-1,-6,-1))
    def inv(w):return tuple(-i for i in reversed(w))
    def comm(a,b):return inv(a)+inv(b)+a+b
    def shorten(w):
        s=[]
        for x in w:
            if s and s[-1]==-x:s.pop()
            else:
                s.append(x)
                if s[-3:]==[x,x,x]:s[-3:]=[-x,-x]
        return tuple(s)
    def cyc(w):
        w=shorten(w)
        while len(w)>1:
            v=shorten(w[-1:]+w[:-1])
            if len(v)>=len(w):break
            w=v
        return min((a[j:]+a[:j] for a in [w,inv(w)] for j in range(len(a))),default=())
    def norm(w,k):
        return cyc(tuple((1 if x>0 else -1)*(1+(abs(x)-1+k*j)%5) for j in range(5) for x in w))
    A=range(1,6)
    R={comm(comm((i,),(j,)),(i,)) for i in A for j in A if i!=j}
    R={cyc(w) for w in R}|{(i,)*5 for i in A}
    if small:R.update(sorted({norm((1,),k) for k in range(1,5)})[:3])
    else:
        for i in [1,2,3]:
            for w in product(alphabet,repeat=i):
                for k in range(5):
                    a=norm(w,k)
                    if 0<len(a)<=10:R.add(a)
    assert len(R)==(28 if small else 67)
    T=[];P=[]
    def add():
        p=len(P)
        assert p<160000
        P.append(p);T.append({});return p
    def get(x):
        while P[x]!=x:
            P[x]=P[P[x]];x=P[x]
        return x
    def go(x,g):
        t=T[get(x)].get(g)
        if t!=None:return get(t)
    def merge(s,t):
        todo=[(s,t)]
        while todo:
            a,b=todo.pop();a,b=sorted([get(a),get(b)])
            if a==b:continue
            P[b]=a
            for g,r in T[b].items():
                if g in T[a]:todo.append((r,T[a][g]))
                else:T[a][g]=r
    def scan(s,w):
        t=get(s);s=t
        for i,x in enumerate(w):
            a=go(s,x)
            if a==None:break
            s=a
        else:merge(s,t);return
        for j in range(len(w)-1,i-1,-1):
            b=go(t,-w[j])
            if b==None:break
            t=b
        else:merge(s,t);return
        for k in range(i,j+1):
            z=t if k==j else add()
            T[s][w[k]]=z;T[z][-w[k]]=s
            s=z
    a=add();H=[(1,)]+[comm((1,),(i,)) for i in range(2,6)]
    for w in H:scan(a,w)
    c=0;ws=sorted(R,key=lambda w:(len(w),w))
    while c<len(P):
        if get(c)==c:
            for w in ws:scan(c,w)
        c+=1
    V={i for i in range(len(P)) if get(i)==i}
    for c in V:
        for g in alphabet:assert go(go(c,g),-g)==c
        for w in ws+(H if c==0 else []):
            z=c
            for g in w:z=go(z,g)
            assert z==c
    print('C163-164',len(R),len(V),len(P))
    assert len(V)==(3125 if small else 625)
for s in (False,True):cosets(s)

# C196,197: K5,5 cycle geometry, mixed 25/5 RREF and all BCH interpolation inputs
def k55():
    I=range(5)
    M=[{(x,(a*x+c)%5) for c in z for x in I} for a in range(1,5) for z in combinations(I,2)]
    def touch(x,y):return x!=y and (x[0]==y[0] or x[1]==y[1])
    assert len(M)==40
    for A,B in combinations(M,2):
        C=A&B
        assert all(sum(touch(x,y) for y in C)<=1 for x in C)
    def lift(w,x=0,y=0):
        out=[]
        for i,k in enumerate(5*w):
            if x*y:out.append(((x-1)*4+y-1,(-1)**i))
            if i%2:y=(y+k)%5
            else:x=(x+k)%5
        return out
    def vec(w):
        a=[0]*16
        for i,k in w:a[i]+=k
        return a
    def sub(v,r,q):return [a-q*b for a,b in zip(v,r)]
    def reduce(v,B):
        for i in sorted(B):
            if v[i]:v=sub(v,B[i],v[i])
        return v
    def rref(A,p=5,n=99):
        W=[list(v) for v in A];B={}
        for i in range(min(n,len(W[0]))):
            j=next((j for j,v in enumerate(W) if v[i]%5),None)
            if j==None:continue
            u=W.pop(j)
            s=pow(u[i],-1,p)
            r=[x*s%p for x in u]
            W=[[x%p for x in sub(v,r,v[i])] for v in W]
            for t,v in B.items():B[t]=[x%p for x in sub(v,r,v[i])]
            B[i]=r
        return B,W
    R=[lift([i,j],x,y) for i,j in product(range(1,5),repeat=2) for x,y in product(I,repeat=2)]
    A,_=rref(list(map(vec,R))); F=[i for i in range(16) if i not in A]
    assert len(A)==10
    E=[[int(i==j) for j in range(16)] for i in range(16)]
    Q=[[reduce(e,A)[j]%5 for j in F] for e in E]
    def bch(w):
        x=[0]*6;c=[0]*15
        for i,k in w:
            y=Q[i]
            for l,(a,b) in enumerate(combinations(range(6),2)):
                c[l]+=3*k*(x[a]*y[b]-x[b]*y[a])
            x=sub(x,y,-k)
        return vec(w)+[v%5 for v in c]
    rows=list(map(bch,R))
    P,_=rref(rows); B,W=rref(rows,25,16)
    def div(v):
        assert all(x%5==0 for x in v[:16])
        return [(x//5)%5 for x in v[:16]]+[x%5 for x in v[16:]]
    D,_=rref(list(map(div,W)))
    print('C196',len(A),len(P),len(B),len(D))
    assert (len(P),len(B),len(D))==(17,10,13)
    for e in E:assert all(x%5==0 for x in reduce(div(reduce([5*x for x in e]+[0]*15,B)),D))
    gen=[[i,j,-i,-j] for i,j in product(range(1,5),repeat=2)]
    def inv(r):return [0]+[-x for x in reversed(r)]+[0]
    for tests in [[[]]+gen+[g+g for g in gen]+[g+h for g,h in combinations(gen,2)],
          [g+h+inv(g)+inv(h) for g,h in combinations(gen,2)]]:
        for t in tests:
            for i,j in product(I,repeat=2):
                v=bch(lift(t+[i,j]))
                assert all(x%5==0 for x in reduce(v,P))
        print('C196 fifth powers',len(tests)*25)
k55()

# C106,109,172: explicit arithmetic witnesses, not the general asymptotic arguments.
def words():
    from collections import Counter
    count=0
    for B in range(2,101,2):
        for u,v in product(range(B),repeat=2):
            s=1 if u<B//2 else -1
            if not 0<=v-s<B:continue
            t=u+s*B//2
            assert 0<=t<B and t-s*B//2==u and (t<B//2)==(s<0)
            assert t+B*v+t+B*(v-s)==2*(u+B*v)
            count+=1
    print('C106',count)
    for L in range(1,11):
        r=L+1;p=2**r-1;m=r*p;M=(1<<m)-1
        ns=[(M//(p*p)+j*(M//p))<<(L-1) for j in range(3)]
        assert ns[2]<1<<(m+L-1) and ns[0]+ns[2]==2*ns[1]
        ws=[format(i,'0%db'%(m+L-1)) for i in ns]
        counts=[Counter(w[k:k+L] for k in range(m)) for w in ws]
        assert counts[0]==counts[1]==counts[2]
        assert all(w.startswith('0'*(L-1)) and w.endswith('0'*(L-1)) for w in ws)
    print('C109 L=1,...,10')
    for w in ['abbabaababbaabababbaababbabaab','bababaabbaabbababaabbaabbababa']:
        lengths=[max(j-i for i in range(len(w)) for j in range(i+1,len(w)+1) if all(w[t]==w[t-p] for t in range(i+p,j))) for p in range(1,14)]
        print('C172',lengths)
        assert [p for p,t in enumerate(lengths,1) if t>=2*p+3]==([12] if w.startswith('b') else [])
words()

# C178 coefficient and C173/180 endpoint comparisons.
from fractions import Fraction as F
def coef(w):return sum(comb(w[:i].count('x'),2) for i,a in enumerate(w) if a=='y')
assert coef('xyxx'*2+'xy'*3+'x')==91
assert coef('xy'+'x'+'yxyy'*3)==48
assert F(9,34)+F(724,1000)+F(196,100000)<F(999,1000)
assert F(1,27*19)<F(1,162)
print('C173/178/180 inequalities and coefficients checked')

