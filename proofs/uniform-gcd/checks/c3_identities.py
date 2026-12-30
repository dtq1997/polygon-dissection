# === 验证类型: 符号证明 (SYMBOLIC-PROOF) ===
# CLAIM: The thirteen local rotation, drift and counting identities below hold.
# REDUCED_EXPR: cancel(lhs-rhs) for each named pair in zero()
# METHOD: cancel-to-0
# FREE_VARS: x Q t k d s q y p v u z M R A B O N D F out inc V a b j end a0 c0 w
# TEETH: yes: omit the main turn, commute the correction across the final rotation
# BRIDGES: none
# VERDICT: symbolic-proof
# ORACLE_SOURCE: uniform-gcd-short.md. Compose rotations on free coordinate x before comparing.
# ORACLE_INDEPENDENCE: independent
# PAPER_EQS: (2), (4), (6), (9), (10), §4.2 and §8
"""[Codex] 核对十三条局部代数等式.

范围. 从作用在点上的平面旋转核对平移量, 入口位移和各个末组的位置.
方法. 对照展开的运动和预期表达式, 化简每一对的差.
前提. 用作除数的旋转因子非零. 三角式先清分母, 取值范围见正文.
判据. 各差作为自由符号的表达式等于零. 计算不判定参数域和全局互斥.
"""
from sympy import symbols, cancel, exp, sin, cos

def teeth_check(difference):
    if cancel(difference) == 0:
        raise AssertionError('incorrect alternative not rejected')


def zero(tag, lhs, rhs):
    assert cancel(lhs-rhs)==0, tag
    print(tag, 0)

x, Q, t, k, d, s, q, y, p, v, u, z = symbols('x Q t k d s q y p v u z', nonzero=True)
# t,k,d denote exponentials of the signed main time, auxiliary step and fold.
def rot(center, angle, point):
    return center+angle*(point-center)

def T(angle, point):
    return rot(1, angle, point)

image=T(d*t, rot(Q,k,T(1/t,x)))
zero('fold',image,T(d,T(k,x)+t*(1-k)*(Q-1)))
zero('reverse',T(t,rot(Q,1/k,T(1/(d*t),image))),x)
teeth_check(image-T(d,x+t*(1-k)*(Q-1)))
zero('W', T(1/(t*k),rot(Q,k,T(t,x)))-x, (1/k-1)*(Q-1)/t)
zero('guard undo', (1/q-1)/p+(q/k-1)/(p*q),(1/k-1)/p)
# k = D^role, s=D^(signed i), q=D^(signed kh*), t=D^(signed j).
def gate(a,b):
    return T(1/(a*b*q),rot(Q,k,T(a*b,x)))
zero('entry normalized drift', (gate(t,s)-gate(t,1))*q/k,
     (1/s-1)*(1-k)*(Q-1)/(t*k))
# M,v,p represent D^m, D^(mk), D^p.
M, R, A = symbols('M R A', nonzero=True)
def W(a,b,c):
    return (1/b-1)*(c-1)/a

def diff(a):
    return W(a,M,R*A)-W(a,M,A)
zero('short direction',diff(p/M)-diff(p*v/M),(1-1/v)*(1-M)*A*(R-1)/p)
zero('class telescope',(1-1/R)*R*(A-1)/(R-1), A-1)
B, O, N, D, F, out, inc = symbols('B O N D F out inc')
zero('resource load',(D+B-O-F-out)-(D-N-inc),B-O+N-F-out+inc)
V,a,b = symbols('V a b', real=True)
# First multiply by cos(V)>0. Euler's formula gives Laurent polynomials.
E=(sin(a)+sin(2*b-a))*cos(V)+sin(V)*(cos(a)-cos(2*b-a))-2*sin(b)*cos(a+V-b)
zero('tangency',E.rewrite(exp).expand(),0)
print('negative control: omitting T^k detected')
# Route endpoints in actual execution order. j, end, a0 are rotations
# about the same auxiliary center, c0 and w are independent translations.
j,end,a0,c0,w=symbols('j end a0 c0 w', nonzero=True)
def H(z,R):
    return rot(Q,R,z)

def label(z):
    return T(1/a0,H(z,a0))

def unlabel(z):
    return H(T(a0,z),1/a0)

zero('S member',H(unlabel(label(c0+H(x,j)))-c0,end),H(x,end*j))
zero('receive',H(unlabel(label(H(y,j))),end),H(y,j*end))
zero('wire send',rot(R,end,unlabel(label(x))+w),rot(R,end,x+w))
# Δ_d is itself a translation: exchanging the two translations is NOT a negative control.
zero('two translations commute',H(unlabel(label(c0+H(x,j))-c0),end),H(x,end*j))
teeth_check(H(unlabel(label(c0+H(x,j))),end)-c0-H(x,end*j))
print('negative control: commuting final rotation with C_j detected')
