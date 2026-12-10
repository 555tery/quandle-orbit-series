from fractions import Fraction as F
# log(x)=2 sum_{j>=0} z^(2j+1)/(2j+1), z=(x-1)/(x+1).
def interval(x,n=50):
 z=(x-1)/(x+1); assert 0<z<1
 lower=2*sum((z**(2*j+1)/F(2*j+1) for j in range(n)),F(0))
 return lower,lower+2*z**(2*n+1)/(F(2*n+1)*(1-z*z))
l,u=interval(F(100000000,58050963)); a,b=interval(F(2)); C=F(25053671906,10**10)
assert 8*u<C*C*a
print('PASS exact log comparison C < 2.5053671906')
