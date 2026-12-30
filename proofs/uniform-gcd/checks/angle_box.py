"""[Codex] Fixed-point rational enclosures for the circular endpoint model only."""
from math import isqrt,factorial
from fractions import Fraction as F
from functools import lru_cache
S=10**18
def i(x):
    if isinstance(x,I):return x
    assert isinstance(x,(int,F,str))
    z=F(x)*S
    return I(z//1,-((-z)//1))
class I:
    __slots__='l','h'
    def __init__(self,l,h):
        assert isinstance(l,int) and isinstance(h,int) and l<=h
        self.l=l;self.h=h
    def __neg__(a):return I(-a.h,-a.l)
    def __add__(a,b):b=i(b);return I(a.l+b.l,a.h+b.h)
    __radd__=__add__
    def __sub__(a,b):return a+-i(b)
    def __rsub__(a,b):return i(b)+-a
    def __mul__(a,b):
        b=i(b)
        t=a.l*b.l,a.l*b.h,a.h*b.l,a.h*b.h
        return I(min(t)//S,-(-max(t)//S))
    __rmul__=__mul__
    def __truediv__(a,b):
        b=i(b); assert b.l>0
        return a*I(S*S//b.h,-(-S*S//b.l))
    def root(a):
        assert a.l>=0
        return I(isqrt(a.l*S),isqrt(a.h*S)+1)
    def __repr__(a):return str((a.l/S,a.h/S))
@lru_cache(None)
def value(x,parity):
    assert abs(x)<=4*S
    v=F(x,S)
    y=sum((-1)**(j//2)*v**j/factorial(j) for j in range(parity,37,2))
    err=i(F(4**37,factorial(37))).h
    return i(y)+I(-err,err)
def trig(x,parity):
    b=(x.l+x.h)//2
    return value(b,parity)+I(-(x.h-b),x.h-b)
def sn(x):return trig(x,1)
def cs(x):return trig(x,0)
def tan(x):return sn(x)/cs(x)
def arctan_inv(k):
    n=24
    a=sum(F((-1)**j,(2*j+1)*k**(2*j+1)) for j in range(n))
    return i(a)+I(0,i(F(1,(2*n+1)*k**(2*n+1))).h)
pi=arctan_inv(5)*16-arctan_inv(239)*4
assert 3141592653589793000<pi.l<pi.h<3141592653589794000
def span(a,b):return I(i(a).l,i(b).h)
def clip(a,b,c):
    if a.h<b.l or a.l>c.h:return None
    return I(max(a.l,b.l),min(a.h,c.h))
def halves(x):
    k=(x.l+x.h)//2
    return I(x.l,k),I(k,x.h)
def check(a,n,B,E):
    d=pi/a;A=1+2*sn(d);b=d*i(B);e=i(E)
    X=1+A*sn(b);Y=A*cs(b);p=(X*X+Y*Y).root();P=p*cs(e)
    assert (P-1).l>0 and (d-e).l>0
    def normal(v):return ((Y*cs(v)+X*sn(v))/p,(X*cs(v)-Y*sn(v))/p)
    assert normal(-2*d)[0].l>0 and normal(e)[1].l>0
    assert (normal(e-2*d)[0]-p*sn(e)).l>0
    assert (normal(e-2*d+2*d/n)[0]-P*tan(d/n)).l>0
    assert (sn(d)*2-1).h<0
    cap=d*i('.96'); assert (2*sn(cap)-1).h<0
    s1,c1=sn(cap),cs(cap)
    w=P*tan(d/n)
    todo=[(e-2*d,span(-p*sn(e),w),0),(e,span(-w,-p*sn(e)),0)] if n==1 else [(span(-2*d,0),span(-w,w),0)]
    assert n==1 or e.l==e.h==0
    roots=[(sn(k*d),cs(k*d)) for k in range(1,a)]
    used=set();nodes=0;levels=0
    while todo:
        v,y,j=todo.pop();nodes+=1;levels=max(levels,j)
        assert j<40,(a,n,v,y)
        if n!=1:
            y=clip(y,-p*tan((2*d+I(v.h,v.h))/2),p*tan(-I(v.l,v.l)/2))
            if y is None:continue
        S0,C0=normal(v); X0=S0+y;Z=P-C0
        def valid():
            if min(X0.l,Z.l)<=0:return False
            for k,(s,c) in enumerate(roots,1):
                g=X0/(2*s)
                if g.h>=S:continue
                w0=(1-g*g).root()
                for r in (w0,-w0):
                    sv=s*g+c*r;cv=c*g-s*r
                    if sv.l<=0:continue
                    if (sv*C0-cv*S0).l<=0:continue
                    if ((s1*X0+c1*Z)*cv-(c1*X0-s1*Z)*sv).l<=0:continue
                    used.add(k);return True
            return False
        if valid():continue
        if y.h-y.l>2*(v.h-v.l):todo.extend((v,r,j+1) for r in halves(y))
        else:todo.extend((r,y,j+1) for r in halves(v))
    print('a',a,'n minimum',n,'boxes',nodes,'depth',levels,'k',sorted(used))
if __name__=="__main__":
    for row in [(7,1,'-.35','.26'),(8,1,'-.05','.06'),(7,2,'.15','0'),(8,2,'.55','0')]:check(*row)
