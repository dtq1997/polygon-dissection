"""Check the Ferudun and Mueller triangular-grid certificates and their renderings.

Coordinates [a,b] mean a+b*exp(i*pi/3). A placement [d,r,x,y] conjugates
if r, then rotates d sixth-turns and translates by [x,y].
"""
import cmath
from collections import Counter
import json
from pathlib import Path
from verify_geometry import apply_motion


def require(condition, message):
    if not condition:
        raise ValueError(message)


def place(point, motion):
    a, b = point
    d, reflect, x, y = motion
    if reflect:
        a, b = a+b, -b
    for _ in range(d):
        a, b = -b, a+b
    return a+x, b+y


def unit_edges(poly):
    for (a, b), (x, y) in zip(poly, poly[1:]+poly[:1]):
        u, v = x-a, y-b
        n = max(abs(u), abs(v))
        require(n > 0 and u*u+u*v+v*v == n*n, 'not a grid edge')
        for _ in range(n):
            p = a, b
            a, b = a+u//n, b+v//n
            yield p, (a, b)


def verify(g):
    n, k, cert = g['n'], g['k'], g['lattice']
    ring, motions = cert['boundary'], cert['placements']
    require(n in (3, 6) and len(motions) == len(g['motions']) == k > 0, 'wrong count')
    require(all(len(p) == 2 and all(type(t) is int for t in p) for p in ring), 'bad ring')
    require(all(type(r) is bool and type(d) is int and 0 <= d < 6 and
                type(x) is type(y) is int for d, r, x, y in motions), 'bad placement')
    require(motions[0] == [0, False, 0, 0], 'first placement must be the prototype')
    edges = list(unit_edges(ring))
    # Unit edges of this planar grid cannot cross away from their endpoints.
    require(len({p for p, q in edges}) == len(edges), 'non-simple boundary')
    z = cmath.exp(1j*cmath.pi/3)
    if n == 3:
        outer = [(0, k), (0, 0), (k, 0)]
        origin, scale, cells = k*(1+z)/3, 3**0.5/k, k
    else:
        outer = [(12, 0), (0, 12), (-12, 12), (-12, 0), (0, -12), (12, -12)]
        origin, scale, cells = 0, 1/12, 8
        require(k == 108 and not any(m[1] for m in motions), 'wrong hexagon placements')
        require(ring == [[-1, -1], [2, -1], [0, 1], [-1, 1]], 'wrong trapezoid')
        require(all(a*y-b*x > 0 for (a, b), (x, y) in edges), 'center not strictly inside')
    require(sum(a*y-b*x for (a, b), (x, y) in edges) == cells, 'wrong signed area')
    counts = Counter(unit_edges(outer[::-1]))
    for m in motions:
        image = [place(p, m) for p in ring]
        counts.update(unit_edges(image[::-1] if m[1] else image))
    # Oriented boundary = 0 after subtracting the board. Winding numbers give
    # exact single coverage off edges; closedness extends coverage to the edges.
    require(all(num == counts[q, p] == 1 for (p, q), num in counts.items()), 'unmatched edge')

    def near(actual, point):
        a, b = point
        expected = (a+b*z-origin)*scale
        require(abs(expected-complex(*actual)) < 1e-8, 'viewer disagrees with certificate')

    require(len(g['outer']) == n and list(map(len, g['prototype'])) == [len(ring)], 'bad viewer')
    for actual, exact in zip(g['outer'], outer):
        near(actual, exact)
    for m, rendered in zip(motions, g['motions']):
        for actual, exact in zip(g['prototype'][0], ring):
            near(apply_motion(actual, rendered), place(exact, m))


if __name__ == '__main__':
    directory = Path(__file__).resolve().parents[1]/'data/geometry'
    files = [directory/f'triangle-{k}-ferudun.json' for k in (3, 12, 24, 27)]
    files.append(directory/'hexagon-108-mueller.json')
    for path in files:
        item = json.loads(path.read_text())
        require(item['id'] == path.stem and str(item['k']) == path.stem.split('-')[1], 'wrong id')
        verify(item)
        print('PASS', path.name)
