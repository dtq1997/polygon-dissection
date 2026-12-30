"""[Codex] Extra scalar inequalities in uniform-gcd-short.md, A §2; no floating-point tests.
Uses angle_box fixed-point intervals. The fourth arc uses a quadratic
minimum, not the 200-box subdivision in stairs_box. Run without -O.
"""
from angle_box import i, sn, cs, tan, pi


def positive(*args):
    for z in args:
        assert i(z).l > 0, z


def stairs(a, P, C, gap):
    t, x = pi/a, i('1.26')
    d = 2*sn(t)
    P, C = i(P), i(C)
    # A^2 is computed from the angle at the origin, not via (Z,Y).
    B = (P*P + 1 - 2*P*cs(2*t)).root() - d
    positive(2-P, 1-B, d-B, 3*B-d, P*P-1-x*x, cs(t),
             sn(2*t)-P*tan(t/3), 8*sn(2*t)-1,
             x*x-(d*d*(1-B)+B*B)-i(gap))
    if a > 3:
        positive(x+1-d*d)
    else:
        # Using strict radial monotonicity on arc 4 for a=3 would fail.
        positive(d*d-x-1)
    q = C+t
    if a in (3,4):
        positive(d*sn(q)-x, -cs(q))
    else:
        positive(cs(q), d*d-x*x+B*B+2*d*B*cs(q))
    print('stairs', a, 'gap >', gap, 'fourth arc:',
          'complete square' if a < 5 else 'increasing')


def low_countercheck():
    # a=n=3, rho=.8 and y^2=.15 on the first face.
    # Compare t_plus and t_minus directly with the cutoff angle C0.
    t, y, z, cap = pi/3, i('.15').root(), i('.7'), i('1.245')
    g = y/(2*sn(t))
    h = (1-g*g).root()
    # cos and sin of the positive difference t-asin(g).
    c, s = cs(t)*h + sn(t)*g, sn(t)*h - cs(t)*g
    # rho*sin(t_{+/-}-cap). Also t_minus > -delta > t_e.
    positive(i('1.7')*tan(t/3)-y, s, c,
             (y*c+z*s)*cs(cap)-(z*c-y*s)*sn(cap),
             (z*c+y*s)*sn(cap)-(y*c-z*s)*cs(cap),
             z*cs(t)-y*sn(t))
    print('negative control: a=n=3, rho=.8, first root too late, second valid')


def single():
    for a in (7,8,9):
        t=pi/a
        h=i('.39') if a<9 else i('.45')
        positive(cs(t)-h*(1+3*sn(t)), h-tan(t/2 if a<9 else t),
                 cs(t)-i('.62')*(1+sn(t)), 1-2*sn(t))
    t=pi/9
    b=i('.8')*t
    A=1+2*sn(t)
    x,y=1+A*sn(b),A*cs(b)
    p=(x*x+y*y).root()
    positive(p-i('2.182'),i('2.184')-p,y-x*tan(i('.835')),x*tan(i('.836'))-y,
             i('.835')-2*t-i('.136'),i('.138')+2*t-i('.836'),
             sn(i('.136')+t)-i('.46'),i('.46')-p*tan(t/2),
             4*i('1.872')*i('.17')-i('1.064')*i('1.064'),tan(i('.87'))-i('1.17'),
             pi/2-i('.87')-i('1.65')*t,i('.35')-t,
             i('1.65')*(1+cs(i('1.25875'))*(1-i('.5775')*i('.5775')/24))-i('2.1'))
    t=pi/10
    positive(i('.315')-t, i('.327')-tan(t), cs(i('.882'))-i('.63'),
             i('.91')-(i('1.63')+i(1)/i('1.63')+i('.504'))*i('.327'),
             cs(i('.252'))-i('.91'))
    print('single: scalar bounds for 7,8,9 and uniform tail verified')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('assertions required')
    for row in [(3,'1.7','1.245','.08'),(4,'1.7','.965','.39'),
                (5,'1.907','.85','.68'),(6,'1.85','.75','.82')]:
        stairs(*row)
    single()
    low_countercheck()
    try:
        stairs(3,'1.7','1.245','.09')
    except AssertionError:
        print('negative control: replacing .08 by .09 was rejected')
    else:
        raise AssertionError('negative control passed')
