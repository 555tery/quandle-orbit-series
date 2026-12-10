from fractions import Fraction as F
from math import lcm,ceil
from pathlib import Path
P=Path(__file__).parent
n,m,Q=32768,128,2**22
a=F(336557,500000); k=F(4679,16384); g=a*(1/(2*k)-2); e=F(-1711,10**6); h=F(1723,10**6); c=F(916,10**6); d=F(-26,10**6); r=k+F(1,256); b=c*r+d
lo,hi=F(-3,8),F(5,8); tl,th=F(-5,4),F(3,4)
ss=[lo,F(0),F(1,4),k,r,hi]
def v(s,t):
 if s<=F(1,4): return g*s+e*t
 if s<=k: return (g+2*a)*s-a/2+e*t
 if s<=r: return e*t+256*(s-k)*(h*t+b)
 return (e+h)*t+c*s+d
def endpoints(s,t):
 w=v(s,t); A=w-a/3; B=A+2*a*(F(1,2)+min(0,s)); D=2*a/3-2*w; E=D-4*a*max(0,min(F(1,4),s)); return A,B,E,D
for s in ss:
 for t in (tl,th):
  p=(v(s,t)-g*s-e*t)/(2*a); A,B,E,D=endpoints(s,t)
  assert 0<=p<=max(0,s-F(1,4)) and p<F(1,4)
  assert lo<=A<=B<=hi and lo<=E<=D<=hi and tl<=s<=th and tl<=-2*s<=th
assert all((s-lo)*n==int((s-lo)*n) for s in ss)
# exact maxima: pure s curvature of Tf bounded by Cs*Ls+Ct*Lt; pure t by Ctt*Ls
Cs=Ct=Ctt=F(0)
for l,u in zip(ss,ss[1:]):
 for t in (tl,th):
  A,B,E,D=[(y-x)/(u-l) for x,y in zip(endpoints(l,t),endpoints(u,t))]
  Cs=max(Cs,(A*A+B*B)/(2*a)+(E*E+D*D)/(4*a))
  Ct=max(Ct,(abs(A)+abs(B))/a+(abs(E)+abs(D))/a)
 for s in (l,u):
  A,B,E,D=[(y-x)/(th-tl) for x,y in zip(endpoints(s,tl),endpoints(s,th))]
  Ctt=max(Ctt,(A*A+B*B)/(2*a)+(E*E+D*D)/(4*a))
assert Cs<=7 and Ct<=11 and Ctt<=F(14,10**6)
print('PASS domain and derivative bounds:',float(Cs),float(Ct),float(Ctt),flush=True)
with (P/'rows.txt').open('w') as out:
 for i in range(n+1):
  s=lo+F(i,n); a0=endpoints(s,tl); a1=endpoints(s,tl+F(2,m));
  for x,y in zip(a0,a1):
   z=(x-lo)*n*Q; dz=(y-x)*n*Q; den=lcm(z.denominator,dz.denominator); print(int(z*den),int(dz*den),den,file=out)
