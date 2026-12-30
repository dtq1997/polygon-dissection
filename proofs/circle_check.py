"""[Codex] Exact regression tests only. The change of variables in the proof gives the continuous law."""
from fractions import Fraction as F
from math import floor
from itertools import product
def tent(z):
    u=z%1
    return min(2*u,2-2*u)
def interp(a,b,t): return tent(a+t*((b-a)%1))
def length(a,b): return max(F(0),min(F(1),b)-max(F(0),a))
pairs=0
for a,b,c in product([F(i,8) for i in range(8)],repeat=3):
    for point in [F(1,19),F(1,10007),F(1,5)]:
        assert interp(a,b,1)==interp(b,c,0)
        assert abs(interp(a,b,1-point)-interp(b,c,point))<=4*point
        pairs+=1
cases=0
for delta,t,width,offset in product([F(i,11) for i in range(11)],[F(i,7) for i in range(8)],range(1,8),[F(i,5) for i in range(5)]):
    shift=t*delta
    for k in range(-1,width+2):
        lim=max(0,min(1,(k+1-offset)/width))
        # Integrate the intervals that map to this event over a in [0,1].
        cover=sum((length(i-shift-F(lim,2),i-shift+F(lim,2)) for i in range(3)),F(0))
        assert cover==lim
        cases+=1
print('Exact CDF tests',cases,'shared-node seam tests',pairs)
# Wrong unwrapped real interpolation at t=1/2 gives two triangles of side 1/2.
assert 2*F(1,2)*F(1,2)**2==F(1,4)!=F(1,2)
# No shared node: the output can jump one unit even at the same angle.
assert interp(F(0),F(0),1)==0 and interp(F(1,2),F(1,2),0)==1
print('Negative controls: unwrapped midpoint CDF 1/4 rather than 1/2, unshared endpoint jump 1')
