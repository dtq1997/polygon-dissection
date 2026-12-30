"""[Codex] Independent algebra for join.md. The arbitrary layer is an angle beta.
Geometric disjointness and the small-angle estimates are in the accompanying proof."""
from sympy import Matrix,symbols,together,cancel
x,u,c,q,v=symbols('x u c q v')
def rot(t):
    return Matrix([[1-t*t,-2*t],[2*t,1-t*t]])/(1+t*t)
z=Matrix([x,u])
R=rot(q)
M=rot(v)
ctr=Matrix([c,0])
def T(z):return ctr+R*(z-ctr)
def inv(z):return ctr+R.T*(z-ctr)
def B(z):
    a,b=T(z)
    return Matrix([-a,b])
a=2*c*(1-R[0,0]);Delta=2*c*q
def coords(z):
    x,u=z
    return Matrix([(x-q*u)/(2*a),(u+q*x)/Delta,x/a,B(z)[0]/a])
s,Y,t,g=coords(z)
C=2*R[0,0]
mu=2*M[0,0]
eps=2-C
def check(a,b,negative=False):
    L=list(a-b)if isinstance(a,Matrix)else [a-b]
    assert any(cancel(together(z)).as_numer_denom()[0]!=0 for z in L)==negative
if __name__=='__main__':
    check(2*g,2*Y-1-2*t)
    check(4*s,(1+q*q)*(2*t-Y))
    check(coords(B(z))[:2,:],Matrix([-s,Y-1]))
    F=T(-ctr+R.T*(B(z)+ctr))
    check(coords(F)[:3,:],Matrix([1-s,Y-1-C,g+1]))
    ell=M[1,0]/R[1,0]
    m=((M*R.T)[0,0]-M[0,0])/(1-R[0,0])
    Q=ctr+(M*R.T)*((-ctr+R*(ctr+M.T*(z-ctr)+ctr))-ctr)
    check(Q,z+2*(M-M*R.T)*ctr)
    check(coords(Q)-coords(z),Matrix([-ell,mu,-m,m+mu]))
    check(coords(inv(Q))[1],Y+mu+1+eps*(m-t))
    check(coords(inv(Q))[3],m-t)
    check(coords(inv(Q))[3],m+t,True)
    check(2*(R*R)[0,0],2-4*eps+eps**2)
    print('all affine identities and sign control checked')
