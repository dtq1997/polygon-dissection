"""[Codex] Apply the geometry tests to an explicit element of the translation module."""
import placement as b
from sympy import sqrt, Rational as R, simplify, expand
t=(sqrt(5)-1)/2
# t^(-1)=1+t
k=15849
assert simplify(t*(1+t)-1)==0
b.c=simplify(b.s*expand((1+t)**30)/(60*k))
b.pos(b.c-R(114999,100000))
b.pos(R(115,100)-b.c)
assert simplify(b.s/(12*b.c)-5*k*expand(t**30))==0
b.q=simplify((b.c-(b.L-1)*b.m)*b.p*b.p)
b.N=(b.q,b.q*b.m-1)
b.check_extrema()
print('candidate in (1.14999,1.15000)')

from sympy import I, symbols
zeta=t/2+2*b.p*b.s*I
def eq(x,y):return simplify(expand(x-y))==0
assert eq(zeta**5,1)
assert eq(-I*zeta,b.V[0]+I*b.V[1])
assert eq(-I*zeta**2,b.E[0]+I*b.E[1])
assert eq(-I*(zeta-1),-2*b.s*zeta**3)
assert eq(-I*(zeta**2-zeta),-2*b.s*zeta**4)
assert eq(b.S[0]+I*b.S[1]+I*zeta**2,-b.s)
assert not eq(-I*(zeta-1),-2*b.s*zeta**4)
assert not eq(b.s/(12*b.c),5*(k+1)*expand(t**30))
x,y,d,c=symbols("x y d c")
w=(x,y)
def T(w):return (d*w[0]+(1-d)*c,w[1]/d+(1-1/d)*c)
def H(w):return (d*w[0]-(1-d)*c,w[1]/d-(1-1/d)*c)
def S(w):return (-w[1],-w[0])
def test(w,v):return all(eq(a,b) for a,b in zip(w,v))
assert test(S(H(S(T(w)))),w)
assert test(T(T(S(H(H(w))))),S(w))
assert not test(T(T(S(H(w)))),S(w))
print("reflection, vertex vectors and three negative controls passed")
