#!/usr/bin/env python3
"""Conditional algebraic closure of N=22, class 11405.
Usage: python verify_n22_algebraic.py path/to/checkpoint.zip
Requires NumPy. All certificate comparisons are exact integer/rational.
This verifies the local certificate, not the previous global cover.
"""
import sys, math, zipfile, io, json
from fractions import Fraction as F
import numpy as np
z=zipfile.ZipFile(sys.argv[1])
G=8388608
PREFIX='n22_triple_cpp/fixed_cover/'
a=np.frombuffer(z.read(PREFIX+'cover_11405_8388608.leaves'),dtype='<i8').reshape(-1,2,9)
assert len(a)==1072189
assert np.all(a[:,0,:]>0)
print('All lower radial endpoints strictly positive; minimum:',int(a[:,0,:].min()))
assert np.all(a[:,0]<=a[:,1]) and np.all(a>=0) and np.all(a<=G)
assert len(z.read(PREFIX+'cover_11405_8388608.pending'))==0
t=np.load(io.BytesIO(z.read(PREFIX+'cover_11405_8388608.tables.npz')))
c=np.array([1,1,1,2,2,1,1,2,2])
meta=json.loads(z.read(PREFIX+'cover_11405_8388608.json'))
assert meta['id']==11405 and meta['grid']==G and meta['R']=='5.4397189591' and meta['gap']==c.tolist() and meta['out'][2]==len(a) and meta['out'][3]==0
assert np.array_equal(np.load(io.BytesIO(z.read(PREFIX+'classes_22_13_9.npy')))[11405],c)
refl=np.array([3,2,1,0,8,7,6,5,4])
assert all(c[i]==c[refl[(i+1)%9]] for i in range(9))
sel=a[:,1,1]<a[:,0,2]
other=a[:,1,2]<a[:,0,1]
assert np.all(sel|other) and not np.any(sel&other)
lo=a[sel,0].min(0);hi=a[sel,1].max(0)
assert np.all(a[other,0].min(0)[refl]>=lo)
assert np.all(a[other,1].max(0)[refl]<=hi)
assert sel.sum()==536095 and other.sum()==536094
Bf=F('4.4397189591');Qf=Bf-4/Bf
keys=t['keys'];ix={int(k):j for j,k in enumerate(keys)}
H=t['H'];D=t['D'];al=int(t['alpha']);tau=int(t['tau'])
# Validate the angular bounds used here, independently of stored table generator.
def atan_bounds(x,n=25):
 s=sum(((-1)**i*x**(2*i+1)/(2*i+1) for i in range(n)),F(0))
 v=s+(-1)**n*x**(2*n+1)/(2*n+1)
 return min(s,v),max(s,v)
a0,a1=atan_bounds(F(1,5));b0,b1=atan_bounds(F(1,239))
pi_lo=16*a0-4*b1;pi_hi=16*a1-4*b0
assert F(tau,10**8)>=2*pi_hi
def check_angle(n,c):
 if n==0:return
 q=F(int(n),10**8)
 assert 0<q<=pi_lo
 assert sum(((-1)**j*q**(2*j)/math.factorial(2*j) for j in range(12)),F(0))>=c
check_angle(al,1-2/(Bf*Bf))
for l in lo:
 r=Qf*int(l)/G
 check_angle(H[ix[int(l)]],(Bf*Bf+r*r-4)/(2*Bf*r))
for i in range(9):
 for j in range(9):
  if i==j:continue
  for u in (lo[i],hi[i]):
   for v in (lo[j],hi[j]):
    r=Qf*int(u)/G;s=Qf*int(v)/G
    check_angle(D[ix[int(u)],ix[int(v)]],(r*r+s*s-4)/(2*r*s))
assert tau-12*al-2*int(H[ix[int(lo[6])]])==95
# Exact difference-constraint closure.
W=np.zeros((9,9),dtype=np.int64)
for i in range(9):
 for step in range(1,9):
  j=(i+step)%9; C=sum(c[(i+v)%9] for v in range(step))
  d=min(D[ix[int(u)],ix[int(v)]] for u in [lo[i],hi[i]] for v in [lo[j],hi[j]])
  W[i,j]=max(d,H[ix[int(lo[i])]]+H[ix[int(lo[j])]]+(C-1)*al)-(tau if j<i else 0)
for k in range(9):W=np.maximum(W,W[:,k,None]+W[None,k,:])
assert np.all(W.diagonal()==0)
print('Cover localization:',len(a),'boxes;',sel.sum(),other.sum(),'mirror branches')
print('Integer radial bounds:',lo,hi)
print('Angular bounds (1e-8 rad):',W[6,:],-W[:,6])

# interval arithmetic using exact fixed point; AD vector with interval endpoints stored as Python ints
from math import isqrt
SCALEI=1<<256
class I:
 def __init__(self,a,b=None,raw=False):
  if raw:self.l=a;self.u=b
  else:
   from fractions import Fraction
   a=Fraction(str(a));b=a if b is None else Fraction(str(b))
   self.l=a.numerator*SCALEI//a.denominator;self.u=-(-b.numerator*SCALEI//b.denominator)
 def __add__(x,y):
  if not isinstance(y,I):y=I(y)
  return I(x.l+y.l,x.u+y.u,True)
 __radd__=__add__
 def __neg__(x):return I(-x.u,-x.l,True)
 def __sub__(x,y):return x+-y if isinstance(y,I) else x+-I(y)
 def __rsub__(x,y):return -x+y
 def __mul__(x,y):
  if not isinstance(y,I):y=I(y)
  s=[x.l*y.l,x.l*y.u,x.u*y.l,x.u*y.u]
  return I(min(s)//SCALEI,-(-max(s)//SCALEI),True)
 __rmul__=__mul__
 def __truediv__(x,y):
  if not isinstance(y,I):y=I(y)
  assert y.l*y.u>0,(y.l/SCALEI,y.u/SCALEI)
  return x*I(SCALEI*SCALEI//y.u,-(-SCALEI*SCALEI//y.l),True)
 def sqrt(x):
  assert x.l>=0,(x.l/SCALEI,x.u/SCALEI)
  return I(isqrt(x.l*SCALEI),isqrt(x.u*SCALEI)+1,True)
 def __repr__(x):return f'[{x.l/SCALEI:.8g},{x.u/SCALEI:.8g}]'
N=31
zero=I(0); one=I(1)
class AD:
 def __init__(self,v,d=None):
  self.v=v if isinstance(v,I) else I(v);self.d=[zero]*N if d is None else d
 def __add__(x,y):
  if not isinstance(y,AD):y=AD(y)
  return AD(x.v+y.v,[a+b for a,b in zip(x.d,y.d)])
 __radd__=__add__
 def __neg__(x):return AD(-x.v,[-a for a in x.d])
 def __sub__(x,y):return x+-y if isinstance(y,AD) else x+-AD(y)
 def __rsub__(x,y):return -x+y
 def __mul__(x,y):
  if not isinstance(y,AD):y=AD(y)
  return AD(x.v*y.v,[a*y.v+b*x.v for a,b in zip(x.d,y.d)])
 __rmul__=__mul__
 def __truediv__(x,y):
  if not isinstance(y,AD):y=AD(y)
  v=x.v/y.v
  return AD(v,[(a-v*b)/y.v for a,b in zip(x.d,y.d)])
 def sqrt(x):
  v=x.v.sqrt()
  return AD(v,[a/(v*2) for a in x.d])
def add(x,y):return (x[0]+y[0],x[1]+y[1])
def sub(x,y):return (x[0]-y[0],x[1]-y[1])
def mul(x,y):return (x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0])
def norm2(x):return x[0]*x[0]+x[1]*x[1]
def iv_fw(w,rl='5.4397189590',ru='5.4397189591'):
 def var(v,i):
  d=[zero]*N;d[i]=one;return AD(v,d)
 p=[var(I(2,str(2+w)),i) for i in range(30)]
 b=var(I(rl,ru),30)-1; Y=[None]*13;Y[7]=(-b,AD(0))
 def rot(d):
  return (1-d*d/(b*b*2), d*(1-d*d/(b*b*4)).sqrt()/b)
 for j in range(7,13):Y[(j+1)%13]=mul(Y[j],rot(p[j-1]))
 for j in range(6,0,-1):
  u,v=rot(p[j-1]);Y[j]=mul(Y[j+1],(u,-v))
 def inter(A,C,u,v):
  D=sub(C,A);d2=norm2(D);w=(u*u-v*v+d2)/(d2*2)
  return add(A,mul(D,(w,(u*u/d2-w*w).sqrt())))
 X=[None]*9
 X[6]=inter(Y[0],Y[1],p[12],p[13])
 for n,(i,j,k) in enumerate([(7,6,2),(8,7,3),(0,8,5),(2,0,7),(3,2,9),(4,3,11)]):
  X[i]=inter(X[j],Y[k],p[14+2*n],p[15+2*n])
 X[5]=inter(X[4],X[6],p[26],p[27]);X[1]=inter(X[0],X[2],p[28],p[29])
 return norm2(sub(X[1],X[5]))-4

CENTERS=[['-1.67433460272047605', '1.80259880664013001'], ['-0.457260535013314997', '0.215547857957402693'], ['-2.44022400752633086', '-0.0449437286228970187'], ['-1.59234701503990558', '-1.85632568878816661'], ['0.314588318797548659', '-2.4593162629783748'], ['1.30845264803188315', '-0.723737484854032104'], ['3.17291076046486555', '0.0'], ['1.97448823882947005', '1.60118189461318229'], ['0.194900577216980856', '2.51390734875401684']]
# implicit derivative interval, nominal coordinates rational rounded to 12 dp, coordinate radii fixed eps
def implicit_cert(eps, width='0.00007', outerw='0.000005'):
 def var(v,i):
  d=[zero]*N;d[i]=one;return AD(v,d)
 p=[var(I(2,str(F(2)+F(outerw)) if i<12 else str(F(2)+F(width))),i) for i in range(30)]
 b=var(I('5.4397189590','5.4397189591'),30)-1
 Y=[None]*13;Y[7]=(-b,AD(0))
 def rot(d):return (1-d*d/(b*b*2), d*(1-d*d/(b*b*4)).sqrt()/b)
 for j in range(7,13):Y[(j+1)%13]=mul(Y[j],rot(p[j-1]))
 for j in range(6,0,-1):
  u,v=rot(p[j-1]);Y[j]=mul(Y[j+1],(u,-v))
 X=[None]*9
 def inter_idx(i,A,C,u,v):
  # local coordinate box
  cx=I(CENTERS[i][0]);cy=I(CENTERS[i][1])
  ex=I(eps); px=cx+I(-ex.u,ex.u,True);py=cy+I(-ex.u,ex.u,True)
  a,b=px-A[0].v,py-A[1].v;c,d=px-C[0].v,py-C[1].v
  det=a*d-b*c
  assert det.l>0
  dx=[];dy=[]
  for k in range(N):
   q=u.v*u.d[k]+a*A[0].d[k]+b*A[1].d[k]
   r=v.v*v.d[k]+c*C[0].d[k]+d*C[1].d[k]
   dx.append((q*d-b*r)/det);dy.append((a*r-q*c)/det)
  X[i]=(AD(px,dx),AD(py,dy))
  widths=[F(outerw)]*12+[F(width)]*18+[F('0.0000000001')]
  return max(sum(F(max(abs(v.l),abs(v.u)),SCALEI)*w for v,w in zip(ds,widths)) for ds in [dx,dy])
 bounds=[]
 bounds.append(inter_idx(6,Y[0],Y[1],p[12],p[13]))
 for n,(i,j,k) in enumerate([(7,6,2),(8,7,3),(0,8,5),(2,0,7),(3,2,9),(4,3,11)]):
  bounds.append(inter_idx(i,X[j],Y[k],p[14+2*n],p[15+2*n]))
 bounds.append(inter_idx(5,X[4],X[6],p[26],p[27]));bounds.append(inter_idx(1,X[0],X[2],p[28],p[29]))
 f=norm2(sub(X[1],X[5]))-4
 return bounds,f

def trig_box(l,u,cos):
 mid=(l+u)/2; er=(u-l)/2
 # Taylor sum using exact rational, alternating series remainder bound via Lagrange
 n=50
 s=sum(((-1)**k * mid**(2*k+(0 if cos else 1))/math.factorial(2*k+(0 if cos else 1)) for k in range(n)),F(0))
 rem=abs(mid)**(2*n+(0 if cos else 1))/math.factorial(2*n+(0 if cos else 1))
 return I(s-er-rem,s+er+rem)
# note I uses str(Fraction) accepted
XX=[]
for i in range(9):
 l=F(int(W[6,i])-95,10**8);u=F(-int(W[i,6])+95,10**8)
 Bmin=F('4.4397189590'); Qmin=Bmin-4/Bmin
 rad=I(Qmin*int(lo[i])/G,Qf*int(hi[i])/G)
 XX.append((rad*trig_box(l,u,True),rad*trig_box(l,u,False)))
for i in range(9):
 for j in range(2):
  diff=XX[i][j]-I(CENTERS[i][j]);assert max(abs(diff.l),abs(diff.u))<I('0.002').l
# outer bound via exact nominal at test, slack displacement <= B * delta
def plain_coords(r0):
 b=(r0 if isinstance(r0,I) else I(r0))-1;Y=[None]*13;Y[7]=(-b,I(0))
 rot=(1-I(2)/(b*b),I(2)*(1-I(1)/(b*b)).sqrt()/b)
 for j in range(7,13):Y[(j+1)%13]=mul(Y[j],rot)
 for j in range(6,0,-1):Y[j]=mul(Y[j+1],(rot[0],-rot[1]))
 def inter(A,C):
  D=sub(C,A);d2=norm2(D)
  return add(A,mul(D,(I('0.5'),(I(4)/d2-I('0.25')).sqrt())))
 X=[None]*9;X[6]=inter(Y[0],Y[1])
 for i,j,k in [(7,6,2),(8,7,3),(0,8,5),(2,0,7),(3,2,9),(4,3,11)]:X[i]=inter(X[j],Y[k])
 X[5]=inter(X[4],X[6]);X[1]=inter(X[0],X[2])
 return X,Y
X0,Y0=plain_coords('5.4397189591')
err=I(Bf*F(95,10**8)+F('0.0000000001'))
YY=[tuple(v+I(-err.u,err.u,True) for v in y0) for y0 in Y0]
edges=[(6,'o',0),(6,'o',1),(7,'i',6),(7,'o',2),(8,'i',7),(8,'o',3),(0,'i',8),(0,'o',5),(2,'i',0),(2,'o',7),(3,'i',2),(3,'o',9),(4,'i',3),(4,'o',11),(5,'i',4),(5,'i',6),(1,'i',0),(1,'i',2)]


# Localization => all 30 independent contact distances lie in the parameter cube.
for i,ty,j in edges:
 assert norm2(sub(XX[i],(XX if ty=='i' else YY)[j])).sqrt().u<I('2.00007').l
assert Bf*F(95,10**8)<F('0.000005')
steps=[(6,YY[0],YY[1]),(7,XX[6],YY[2]),(8,XX[7],YY[3]),(0,XX[8],YY[5]),(2,XX[0],YY[7]),(3,XX[2],YY[9]),(4,XX[3],YY[11]),(5,XX[4],XX[6]),(1,XX[0],XX[2])]
for i,A,C in steps:
 u=sub(C,A);v=sub(XX[i],A)
 assert (u[0]*v[1]-u[1]*v[0]).l>0
# The reference at R=test is inside the local coordinate box.
for i in range(9):
 for j in range(2):
  d=X0[i][j]-I(CENTERS[i][j])
  assert max(abs(d.l),abs(d.u))<I('0.00000001').l
# Uniform interval Jacobian via implicit intersection equations.
# Continuation: the displacement bound is strictly less than the box radius.
bounds,f=implicit_cert('0.002')
assert all(b<F('0.0019') for b in bounds)
assert all(d.u < -SCALEI for d in f.d[:30])
assert f.d[-1].l>64*SCALEI and f.d[-1].u<72*SCALEI
print('Jacobian verified: dF/dp_j < -1; 64 < dF/dR < 72')
print('Maximum displacement bound < 0.0019 (box radius 0.002)')
# Isolate root and verify every noncontact distance on its enclosing interval.
rL='5.43971895907221345548572088220456245009053985410225';rU='5.43971895907221345548572088220456245009053985410226'
fl=iv_fw(0,rL,rL).v;fu=iv_fw(0,rU,rU).v
assert fl.u<0 and fu.l>0
XC,YC=plain_coords(I(rL,rU))
contact=set()
for j in range(1,13):contact.add(tuple(sorted((9+j,9+(j+1)%13))))
for i,ty,j in edges:contact.add(tuple(sorted((i,j if ty=='i' else 9+j))))
contact.add((1,5))
assert len(contact)==31
Z=XC+YC
ds=[norm2(sub(Z[i],Z[j])).l for i in range(22) for j in range(i+1,22) if (i,j) not in contact]
assert min(ds)>I('4.395').u
assert all(norm2(v).u < (I(rL)-1).l**2//SCALEI for v in XC)
print('Root:',rL,'< R* <',rU)
print('31 exact inter-disk contacts and 13 boundary contacts; all 200 noncontact squared distances > 4.395.')
print('Local certificate PASSED. Previous global coverage remains a separate premise.')
