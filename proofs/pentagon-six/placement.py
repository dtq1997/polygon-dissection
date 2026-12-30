"""[Codex] Exact test of extrema and turn slopes at the rational limiting parameters."""
from sympy import sqrt, Rational as R, symbols, simplify
c=R(23,20);L=R(103,100);p=(1+sqrt(5))/4;s=sqrt(10-2*sqrt(5))/4
m=s/p
W=(0,-1); E=(s,p); S=(0,p); V=(2*p*s,1-2*p*p)
q=(c-(L-1)*m)*p*p
N=(q,q*m-1)
def chart(z):
    x,y=z
    a=simplify(((x+c)**2+(y+L)**2-c*c)/(4*c))
    return a,simplify(x-a)
t=symbols('t')
def side(z,w):
    return chart([x+t*(y-x) for x,y in zip(z,w)])
def pos(a):
    assert simplify(a).is_positive, a
def box(z,a,b,d,e):
    for x,m0,m1 in zip(z,(a,d),(b,e)):
        pos(x-R(m0,1000));pos(R(m1,1000)-x)
    print(a,b,d,e)
def check_extrema():
    x,y=side(W,V);u,v=side(V,E);l,r=side(E,S)
    assert simplify(y.diff(t).subs(t,q/V[0]))==0
    for f in [x.diff(t),u.diff(t),-v.diff(t),-l.diff(t),-r.diff(t)]:
        for i in (0,1):pos(f.subs(t,i))
    for z,a in [(W,(0,1,-1,0)),(N,(557,558,180,181)),(V,(785,786,165,166)),(E,(1104,1105,-517,-516)),(S,(735,736,-736,-735))]:
        box(chart(z),*a)
    for a,b,k,tab in [(x,y,4,(242,243,138,139)),(-v,u,1,(-126,-124,789,791)),(-l,-r,2,(-1019,-1017,547,549))]:
        xx=a.subs(t,R(k,10));yy=b.subs(t,R(k,10))
        box((xx,yy),*tab)
        pos(b.diff(t).subs(t,R(k,10)))
        pos((a.diff(t)-2*b.diff(t)).subs(t,R(k,10)))
    pos((c+s)-3*(c-s));pos(R(16,5)*(c-s)-(c+s))
    print("exact slope and ordering checks passed")

if __name__=='__main__':
    check_extrema()
