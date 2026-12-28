import sys
from fractions import Fraction as F
from math import factorial,ceil,floor
from pathlib import Path
import numpy as np
S=10**8; B=F('4.4397189591'); Q=B-4/B

def atan(x,n=25):
 a=sum((-1)**i*x**(2*i+1)/(2*i+1) for i in range(n));b=a+(-1)**n*x**(2*n+1)/(2*n+1);return min(a,b),max(a,b)
a,b=atan(F(1,5));c,d=atan(F(1,239));pil=16*a-4*d;pih=16*b-4*c; floorpi=floor(pil*S)
coef=[(-1)**j*(factorial(22)//factorial(2*j))*S**(22-2*j) for j in range(12)]; den=factorial(22)*S**22

def check(a,n,d):
 if a==0:return True
 assert 0<a<=floorpi
 x=a*a; p=coef[-1]
 for z in coef[-2::-1]:p=p*x+z
 return p*d>=n*den

root=Path(sys.argv[1]); total=0; files=sorted((root/'n22_cpp').glob('cover*.tables.npz'))+sorted((root/'n22_triple_cpp'/'fixed_cover').glob('cover*.tables.npz'))
assert len(files)==15
for f in files:
 G=int(f.name.split('.')[0].split('_')[-1]);z=np.load(f); H=z['H'];D=z['D']; keys=list(map(int,z['keys']));n=len(keys)
 assert keys==sorted(set(keys)) and keys[0]==0 and keys[-1]<=G and H.shape==(n,) and D.shape==(n,n) and np.array_equal(D,D.T) and (H[1:]>=H[:-1]).all()
 v=Q/G;qn,qd=v.numerator,v.denominator
 for ii,i in enumerate(keys):
  r=v*i
  if r and B-r<2:
   x=(B*B+r*r-4)/(2*B*r);assert check(int(H[ii]),x.numerator,x.denominator)
  else:assert H[ii]==0
  for jj in range(ii,n):
   j=keys[jj];a=int(D[ii,jj])
   if qn*(i+j)<2*qd:assert a==floorpi
   elif not i or not j or qn*abs(i-j)>=2*qd:assert a==0
   else:assert check(a,qn*qn*(i*i+j*j)-4*qd*qd,2*qn*qn*i*j),(G,i,j,a)
 x=1-2/(B*B);assert check(int(z['alpha']),x.numerator,x.denominator)
 assert int(z['tau'])==ceil(2*pih*S) and int(z['pm'])==ceil(2*G/Q)
 assert list(z['mo'])==[ceil(F(k*(k-1),2)*G*G/(Q*Q)) for k in range(22)]
 low=[F(x) for x in ('0','1','1.1547','1.4142','1.7013','2','2','2.3047','2.6131','2.8130','2.9238','3.0296','3.2360','3.3284')];assert list(z['rad'])==[ceil(x*G/Q) for x in low]+[0]*(22-len(low))
 total+=n*(n+1)//2
 print('Exact sparse table passed',f.name,n*(n+1)//2,'pair entries',flush=True)
assert total==195457
print('All sparse tables passed:',total)
