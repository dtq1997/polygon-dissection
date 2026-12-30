"""[Codex] Exact angular enclosures, circular limiting geometry with eta=lambda=0."""
from angle_box import I,S,i,pi,cs,sn,tan,span,clip,halves
def check(a,P,W,C):
    P,W,C=map(i,[P,W,C])
    t=pi/a
    d=2*sn(t)
    Zmax=P-cs(2*t)
    A=(sn(2*t)*sn(2*t)+Zmax*Zmax).root()
    B=A-d
    X=i('1.26')
    def pos(x):assert x.l>0,(a,x)
    for x in (P-1-B,B,1-B,X-1,W-X,A-W,W-d,C-t,pi/2-C,2*cs(t/3)*cs(t/3)-P):pos(x)
    pos(W*W-(d*d+B*B+2*d*B*cs(2*t)))
    pos((d*d+B*B+2*d*B*cs(2*t))-X*X)
    for r in [B,i(1)]:
        pos(X-r+d);pos(X-d+r);pos(d+r-X)
    for u in [X,W]:
        pos(2*d*u*cs(C-t)-(u*u+d*d-B*B))
    for k in range(200):
        r=B+(1-B)*I(k*S//200,(k+1)*S//200)
        pos(2*d*r*cs(C+t)-(X*X-d*d-r*r))
    for u in (i(1),X):pos(2*d*u*cs(C-t)-(u*u+d*d-1))
    cap=C-i('.009')
    sc,cc=sn(cap),cs(cap)
    s,c=sn(t),cs(t)
    lim=P*tan(t/3)
    nodes=0;depth=0;used=set()
    todo=[(span(0,2*t),span(-lim,lim),0)]
    while todo:
        v,y,j=todo.pop();nodes+=1;depth=max(depth,j)
        assert j<38,(a,v,y)
        y=clip(y,-P*tan(I(v.h,v.h)/2),P*tan((2*t-I(v.l,v.l))/2))
        if y is None:continue
        sv,cv=sn(v),cs(v)
        Y=clip(sv+y,i(0),i(3))
        if Y is None: continue
        Z=P-cv
        g=Y/d
        if g.h<S and Z.l>0:
            r=(1-g*g).root()
            # angle V=pi/2 + t - asin(g) or pi/2 - t + asin(g)
            vs=c*r+s*g
            vc=c*g-s*r
            def inside(w):
                return ((sc*Y+cc*Z)*w-(cc*Y-sc*Z)*vs).l>0
            if vs.l>0 and inside(vc):
                used.add('R');continue
            if vs.l>0 and (vs*cv+vc*sv).l>0 and inside(-vc) and Y.l>0:
                used.add('Rinv');continue
        if y.h-y.l>v.h-v.l:todo.extend((v,z,j+1) for z in halves(y))
        else:todo.extend((z,y,j+1) for z in halves(v))
    print(a,'P',P,'B',B,'boxes',nodes,'depth',depth,sorted(used))
for row in [(3,'1.7',2,'1.245'),(4,'1.7','1.72','.965'),(5,'1.907','1.72','.85'),(6,'1.85','1.47','.75')]:check(*row)
