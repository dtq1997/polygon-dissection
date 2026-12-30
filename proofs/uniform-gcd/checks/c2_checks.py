"""[Codex] uniform-gcd-short.md, B. Symbolic cancellations; small integer negative controls.
Not a verifier for all geometry, existence of the isometries, or the theorem.
"""
from fractions import Fraction as F
from sympy import symbols, sin, cos, simplify, trigsimp, sqrt, diff, expand_trig


def zero(name, lhs, rhs):
    a = trigsimp(simplify(expand_trig(lhs - rhs)))
    assert a == 0, (name, a)
    print('symbolic', name, a)


C, S, M, t, g, v, w, phi, lam, rho, b, Y, u, a = symbols(
    'C S M t g v w phi lam rho b Y u a', real=True)
zero('limiting separation', 1 + 4*(1-C**2) - (2-C)**2, (1-C)*(1+5*C))
s = g+M*v
zero('lower thin region', diff(s**2+4-4*sqrt(s**2-v**2), v),
     2*M*s-4*(M*s-v)/sqrt(s**2-v**2))
# Complex normal and tangent components as real vectors in global coordinates.
def dot(n, x, y):
    return cos(n)*x+sin(n)*y


def tangent(n, x, y):
    return dot(n, y, -x)


# H^lambda T H^-lambda has center obtained by moving +1 by H^lambda.
ex, ey = -1+2*cos(lam), 2*sin(lam)
x, y = 1+rho*cos(t), rho*sin(t)
zero('conjugate radial (D)', dot(t, ey-y, x-ex), 4*sin(lam/2)*cos(t-lam/2))
zero('conjugate age', tangent(w,x-ex,y-ey) - tangent(w,x-1,y),
     -4*sin(lam/2)*cos(w-lam/2))
zero('T at H polar point', dot(phi,-S*sin(phi),-2+S*cos(phi)), -2*sin(phi))
zero('H at T polar point', dot(t,-y,x+1),2*sin(t))
# T^-lambda H^-1 T^lambda has center T^-lambda(-1).
x, y = -1+S*cos(phi), S*sin(phi)
ex, ey = 1-2*cos(lam), 2*sin(lam)
zero('tilt column',dot(phi, y-ey, ex-x),-2*(sin(phi+lam)-sin(phi)))
zero('tilt depth', -dot(w, y-ey, ex-x)+tangent(w,x-1,y), 2*sin(w+lam))
# derivative of the H-exit time. Differentiate the normal equation at the exit.
ex, ey = -1+2*cos(lam), 2*sin(lam)
zero('exit normal numerator',tangent(w,x-ex,y-ey)-tangent(w,x+1,y),2*sin(w-lam))
D = 2*sin(w-lam)/sqrt(S**2-C**2)-1
zero('speed derivative',diff(D,S)+a*diff(D,lam),
     -2*a*cos(w-lam)/sqrt(S**2-C**2)-2*sin(w-lam)*S/(S**2-C**2)**(F(3,2)))
zero('vertical H root', (C+2*cos(u))*sin(t)-sin(2*t),
     sin(t)*(C+2*cos(u)-2*cos(t)))
zero('upper S', (1+rho*cos(t)+1)**2+(rho*sin(t))**2,4+rho**2+4*rho*cos(t))
m, k, L, i, j, kp, kn, ki, K = symbols('m k L i j kp kn ki K', integer=True)
A=lambda l,h:l*(m+b)+m*(h-K)
zero('stair slots',A(i+1,kn)-A(i,ki)-b,m*(1+kn-ki))
zero('stair end',m*(L+b+kp-K)-A(m-1,ki)-b,m*(L-m+1+kp-ki))
# formal coefficients of the two independent physical classes, modulo m
plain, half = symbols('plain half')
zero('released minus desired half-turn correction',
     (m-1)*(plain+(m-1)*half) - (-plain+half), m*(plain+(m-2)*half))
assert simplify((m-1)*(plain+(m-1)*plain)-(-plain+half)-m*(plain+(m-2)*half)) != 0
# Exact rational comparisons, no rounding nearest at the endpoints.
assert 2*F(7071,10000)**2 < 1 < 2*F(7072,10000)**2
assert F(239,100)-F(2,40)>F(233,100)
assert F(188,100)**2 < 4-4*F(34,100)**2
assert 4+F(1734,1000)**2-F(1734,1000) < F(230,100)**2
assert F(233,100)**2 < 4+F(70,100)**2+4*F(70,100)*F(4,10)
assert 4-F(1775,1000)**2>4*F(46,100)**2
assert 1+F(1765,1000)**2>4 and F(1745,1000)**2>3
assert F(265,1000)/F(69,100)<F(385,1000)
print('rational margins checked')
count=0
for m in range(3,18):
    for remain in range(m):
        for p in range(m):
            for e in range(m):
                for d in (1,m-1):
                    L=40*m+remain
                    P=15*m+p
                    t=(P-e)%m
                    h=(L-e-t-d)%m
                    before=list(range(4*m+e,4*m+e+t))
                    after=list(range(27*m+t+e,27*m+t+e+d+h))
                    for paid in (before+after,before+list(range(P,P+d))+after[d:]):
                        slots=list(range(e))+paid
                        assert slots==sorted(set(slots))
                        assert all((v-i)%m==0 for i,v in enumerate(slots))
                        assert (L-len(slots))%m==0
                    count+=1
print('two states, finite index tests',count)
# Controls: opening a single block with no late inventory, and using the
# last role instead of the smallest incoming role on the terminal column.
assert (12-1)%3 != 0
assert (12-1-2)%3 == 0
k, b = 1, F(1,4)
assert (3+b)*k+b < (3+b)*2
print('negative controls: m=3 no-ticket substitution and terminal overrun detected')
