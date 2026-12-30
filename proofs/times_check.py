"""[Codex] Exact checks of the ordinary table formulas. No floating point tests.
ORACLE_SOURCE: uniform-gcd-short.md, part A, section 6.1
ORACLE_INDEPENDENCE: independent
"""
from itertools import product
import sympy as s

x, Q, n, u, v, a, h, ell = s.symbols('x Q n u v a h ell')
# n,u,v stand for the unit factors D^(eps*time); a,h,ell for D^role.
def phi(t, power, y):
    pre = 1 + (y-1)/t
    step = Q + power*(pre-Q)
    return 1 + t*(step-1)

def address(a, h, n, u, v):
    return phi(v, 1/h, phi(u, h/a, phi(n, a/ell, x))) - 1

read = address(a, h, n, u, v)
stated = (x-1)/ell + (Q-1)*((1/a-1/ell)*n+(1/h-1/a)*u+(1-1/h)*v)
assert s.cancel(read-stated) == 0
assert s.cancel(read-stated.subs(ell,1)) != 0
w = s.Symbol("w")
assert s.cancel(address(a,h,n,u,v)-address(a,w,n,u,v)
                -(Q-1)*(1/h-1/w)*(u-v)) == 0
yy = s.Symbol("y")
reverse = phi(v, 1/h, phi(u, h/a, yy))
assert s.cancel(reverse-phi(1,1/a,yy) -
                (Q-1)*((1/h-1/a)*(u-1)+(1-1/h)*(v-1))) == 0
print('Three conjugations, distinct blockers, reverse cluster: exact residuals zero.')

# If two rounds reuse the same times, both queries can read the
# edge through the center at v, even for distinct n and distinct roles.
assert s.cancel(address(a,ell,n,n,v)-address(w,ell,u,u,v)) == 0
print('Repeated time table: coincident addresses for distinct query slots.')

t, A, H, L = s.symbols("t A H L",real=True)
for direction in (-1,1):
    args = {p:s.exp(s.I*direction*t*b) for p,b in ((a,A),(h,H),(ell,L))}
    derivative = (s.diff(read.subs(args),t).subs(t,0)/s.I/direction)
    assert s.cancel(derivative + L*(x-1)
                    -(Q-1)*((L-A)*n+(A-H)*u+H*v)) == 0
print('Both signed directions: exact first derivatives zero after subtraction.')

# Integer enumeration uses the addresses before taking their difference.
# At fixed v, collisions require equality of these projected addresses.
def collisions(m, size, i, j, extra):
    checked = 0
    for l in range(m):
        owners = {}
        for role,k in product(range(m),range(1,size+1)):
            if role == l:
                continue
            for mid, ku, kv in product(range(m),range(1,size+1),range(1,size+1)):
                if ku == kv and mid != 0:
                    continue  # all reduce to the same address with mid=0
                value = ((l-role)*(size**3+j)*(m*k+extra) +
                         (role-mid)*(size**3+i)*(m*ku+extra) +
                         mid*(size**3+i)*(m*kv+extra))
                who = owners.setdefault((kv,value),(role,k))
                checked += 1
                if who != (role,k):
                    return checked,(l,kv,who,(role,k))
    return checked,None

count=0
for m,size,i in product((2,3,4,5),(7,13),range(2)):
    checked, witness=collisions(m,size,i,i+1,1)
    assert witness is None, (m,size,i,witness)
    count+=checked
print('Projected addresses checked:', count)
_,witness=collisions(3,13,0,1,0)
assert witness is not None
print('Dropping +1: projected collision (l,kv,first,second)', witness)
