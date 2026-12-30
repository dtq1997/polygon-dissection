"""[Codex] Check an entire piecewise interval template in the exact ordered ring.
The check reconstructs occupations from each selected type, not inverse SAT queries.
"""
import json
from pathlib import Path
from collections import defaultdict
from itertools import product
U=(1,0,0);Z=(0,0,0);K=(2,-1,0);K2=(2,-4,1)
def add(*args):return tuple(map(sum,zip(*args)))
def neg(a):return tuple(-t for t in a)
def profile(i,data):
    if -3<=i<3:return [[tuple(p)+(0,)for p in v]for v in data[str(i)]]
    if i>=3:return [[Z],[Z,K],[K,(4,0,0)]]
    return [[neg(U)],[],[]]
def check(data):
    # Interpret jumps as intervals; missing occupancy zero. Use the left and right tails.
    events=defaultdict(lambda:defaultdict(int));init=defaultdict(int)
    for i in range(-11,11):
        for l,ends in enumerate(profile(i,data)):
            assert list(ends)==sorted(set(ends)) and len(ends)%2==(l==0)
            slots=[(i,0,Z)]
            if l==0:slots.extend([(i,1,Z),(i,2,Z)])
            if l>=1:slots.append((-1-i,0,neg(U)))
            if l==1:slots.append((i,1,Z))
            if l==2:slots.append((-i,1,neg(add(U,K))))
            for k,j,d in slots:
                init[k,j]+=int(l==0)
                for h,x in enumerate(ends):
                    events[k,j][add(x,d)]+=1 if (h+int(l==0))%2==0 else -1
    def relation(terms):
        val=sum(w*init[i,j]for i,j,w,d in terms)
        jump=defaultdict(int)
        for i,j,w,d in terms:
            for x,v in events[i,j].items():jump[add(x,d)]+=w*v
        assert val in (0,1)
        for x in sorted(jump):
            val+=jump[x]
            assert val in (0,1),(terms,x,val)
        assert val==0
    for i in range(-7,7):
        for j in range(3):
            relation([(i,j,1,Z)])
            if j:relation([(i,j-1,1,Z),(i,j,-1,Z)])
        relation([(i-1,0,1,Z),(i,1,-1,K)])
        for k in (i-1,i-2):
            relation([(k,1,1,Z),(i,2,-1,K2)])
    return True
if __name__=='__main__':
    d=json.loads(Path(__file__).with_name('ramp1.json').read_text())
    print('reference',check(d))
    failed=total=0
    for i,t in product(range(-3,3),range(3)):
        for y in d[str(i)][t]:
            total+=1
            y[1]+=1
            try:check(d)
            except AssertionError:failed+=1
            y[1]-=1
    print('shifted endpoint controls',failed,total)
