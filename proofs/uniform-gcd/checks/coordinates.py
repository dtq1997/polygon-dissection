# === 验证类型: 符号证明 (SYMBOLIC-PROOF) ===
# CLAIM: The angle projection, short-step commutator and released image identities below hold.
# REDUCED_EXPR: cancel((left-right).rewrite(exp).expand()) for each pair
# METHOD: cancel-to-0
# FREE_VARS: delta eps jtheta rho B a b c d s t z origin old new shift q role tau sigma
# TEETH: yes: fix rho at B, omit the shift, omit the commutator, reverse the sign of q
# BRIDGES: none
# VERDICT: symbolic-proof
# ORACLE_SOURCE: uniform-gcd-short.md. Cartesian components and affine actions.
# ORACLE_INDEPENDENCE: independent
# PAPER_EQS: §§2.5,4.5,7.2
"""[Codex] 用坐标核对三处等式.

范围. 只查角度的正弦投影, 定义盒的短步交换误差和撤票后的实物像.
方法. 第一式从两个实坐标计算. 后两式将实际的平面运动写成仿射式.
前提. 用非零旋转因子及其乘积表示有号幂.
判据. 左右差精确化到零. 不检查开片存在性或不同轨道之间的分离.
"""
from sympy import cancel, cos, exp, sin, symbols


def teeth_check(difference):
    if cancel(difference.rewrite(exp).expand()) == 0:
        raise AssertionError('incorrect alternative not rejected')


def same(label, left, right, wrong):
    """同时要求错误的替代式被检出."""
    assert cancel((left - right).rewrite(exp).expand()) == 0, label
    teeth_check(left - wrong)
    print(label, 0, 'negative control detected')


# 把 x_j - 1 转过 -2δ. 其负实部就是所需投影.
delta, eps, jtheta, rho, B = symbols('delta eps jtheta rho B', real=True)
alpha = delta + eps + jtheta
X = cos(2*delta) - rho*sin(2*delta + alpha)
Y = sin(2*delta) + rho*cos(2*delta + alpha)
proj = -(X - 1)*cos(2*delta) - Y*sin(2*delta)
value = rho*sin(alpha) - 2*sin(delta)**2
same('radius', proj, value, value.subs(rho, B))
same('finite shift', proj, value, value.subs(jtheta, 0))

# 对定义盒使用 B_j A^{-1}. s, t 是两个主旋转的线性因子.
a, b, c, d, s, t, z = symbols('a b c d s t z', nonzero=True)
base = c*(t*z-b)/a+d
actual = (c*(s*t*z-b)/a+d)/s
same('box', actual-base, (1/s-1)*(d-c*b/a), 0)

# 从新位置反推原位置, 经伙伴变换再回到真实末点.
origin, old, new, shift, q, role, tau, sigma = symbols(
    'origin old new shift q role tau sigma', nonzero=True)


def turn(center, factor, point):
    return center + factor*(point-center)


new_point = turn(tau, new, z)
old_point = turn(tau, old, z)
representative = turn(sigma, shift, turn(origin, role, old_point))
via_new = turn(origin, role, turn(tau, old/new, new_point))
same('release', turn(sigma, 1/q, representative),
     turn(sigma, shift/q, via_new), turn(sigma, shift*q, via_new))
