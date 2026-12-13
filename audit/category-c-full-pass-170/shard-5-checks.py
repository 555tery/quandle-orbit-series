"""Optional independent check, public parameters of U-20261212-355/399/400. Requires sympy."""
import sympy as s
t,z,x=s.symbols('t z x')
R=s.Rational
pi0=R(355,113)
d=R(155,10000)
bound=1
for k,u0 in [(4,R(644,1000)),(2,R(462,1000)),(1,R(335,1000))]:
    assert bound+24*2*pi0*k*d < 25*u0**2
    bound=u0
A,B,C=R(243,140),R(143,168),1-R(25,168)*R(644,1000)
assert s.expand(A*x+B*(1-2*x**2)+R(25,168)*(1-8*x**2+8*x**4)-1-R(25,21)*x*(x-R(9,10))**2*(x+R(9,5)))==0
P=(1-x**2)*(1-4*x/3)**2
for xi in [-1,1]+s.solve(P.diff(x)):
    assert P.subs(x,xi)<R(145,100)**2
L=((C+3*B/100)**2/(A**2/50+3*B**2/50)-R(3,200)-25*R(335,1000)**2-R(25,3)*R(462,1000)**2-R(644,3000))/24
assert L>R(1466,10000)>R(1413,10000)>2*pi0*d*R(145,100)
assert R(44850-24*1811,90000)<=d and R(44850-24*1810,90000)==R(47,3000)
print('355: exact recursive bounds, polynomial and interval certificate pass')
q=6*t**2+5
r=-1-6*t/q
u=1-6/q
v=1-12/q
U=[r+e for e in [u,-u,v,-v]]
A=[(y-r)**2/2-(y-r)+3*r**2/2 for y in U]
N=1296*t**8+7776*t**7+19872*t**6+29808*t**5+31644*t**4+24840*t**3+13368*t**2+4500*t+769
F=N/q**4
assert s.gcd(N,N.diff(t))==s.gcd(N,q)==1 and s.rem(N,q,t)==729
assert s.cancel(u*u+v*v+6*(r+1)**2-2)==0
assert all(s.cancel(a*a+b**3-F)==0 for a,b in zip(A,U))
assert [s.rem(s.cancel(q**2*a),q,t) for a in A]==[-27,-27,27,27]
h,j=18*z**2-5,6*z**3-15*z
T=j/h
assert s.cancel(q.subs(t,T)-q.subs(t,z)**3/h**2)==0
H=s.cancel(h**8*N.subs(t,T))
A1=[s.cancel(h**4*s.cancel(a*q**2).subs(t,T)) for a in A]
U1=[s.cancel(q.subs(t,z)*h**2*s.cancel(b*q).subs(t,T)) for b in U]
assert all(s.Poly(f,z).domain==s.ZZ for f in [H]+A1+U1)
assert s.degree(H,z)==24 and s.gcd(H,H.diff(z))==1
assert all(s.expand(a*a+b**3-H)==0 for a,b in zip(A1,U1))
def mat(g,arr,var,spec,chars):
    def res(a,p):
        n,d=map(int,s.cancel(a.subs(var,spec)).as_numer_denom())
        return n*pow(d,-1,p)%p
    out=[]
    for p,y,mu in chars:
        assert (y*y-res(g,p))%p==0 and mu%p!=1 and pow(mu,3,p)==1
        out.append([[1,mu,mu**2%p].index(pow(y-res(a,p),(p-1)//3,p)) for a in arr[:3]])
    print('chars',out,'det mod 3 =',s.Matrix(out).det()%3)
    assert s.Matrix(out).det()%3==2
mat(F,A,t,-R(4,5),[(19,9,7),(37,17,26),(61,18,47)])
mat(H,A1,z,-R(2,9),[(19,4,7),(31,6,25),(43,14,36)])
# Integral t and t=1/(2u), respectively u=1/(2t) in Z_2.
rev=s.cancel(N.subs(t,1/(2*x))*(2*x)**8/16)
assert s.Poly(rev,x).domain==s.ZZ
assert all(N.subs(t,i)%8==rev.subs(x,i)%8==1 for i in range(8))
print('399/400: identities, squarefreeness, cubic characters and 2-adic cases pass')
