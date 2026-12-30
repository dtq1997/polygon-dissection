"""Exact check of pentagon certificates in the OpenAI Codex and Cinna Davis format.

python3 site/scripts/verify_pentagon.py path/to/exact/Seventy/463.json ...
Use the source files linked on the construction pages, not rounded viewer JSON.
Coordinates are (a+b*t + (c+d*t)*z)/e, t=(sqrt(5)-1)/2, z=exp(2*pi*i/5).
Text files contain rows of quadruples with e=8 and the original 144-degree turn.
No third-party code or network access is needed.
"""
from collections import defaultdict
from functools import cmp_to_key
import json
import math
from pathlib import Path
import sys


def check(condition, message):
    if not condition:
        raise ValueError(message)


# Arithmetic in Z[t], t^2 = 1-t. All coordinates use one common denominator.
def mul(x, y):
    a, b = x
    c, d = y
    return a*c+b*d, a*d+b*c-b*d


def sub(p, q):
    return tuple(a-b for a, b in zip(p, q))


def sign(x):
    a, b = x
    u = 2*a-b  # sign of u+b*sqrt(5)
    dominant = u if u*u >= 5*b*b else b
    return (dominant > 0) - (dominant < 0)


def det(p, q):
    return sub(mul(p[:2], q[2:]), mul(p[2:], q[:2]))


def rotate(p, steps):
    # z^2 = t*z-1
    a, b, c, d = p
    for _ in range(steps):
        a, b, c, d = -c, -d, a+d, b+c-d
    return a, b, c, d


def mirror(p):
    a, b, c, d = p
    return a+d, b+c-d, -c, -d


def line(p, q):
    # Canonical equation dx*y - dy*x = det(p,q). Normalize by multiplying
    # through by the field conjugate of the first nonzero coefficient.
    u = sub(q, p)
    axis = 0 if u[:2] != (0, 0) else 2
    a, b = u[axis:axis+2]
    check(a or b, 'zero edge')
    factor = (a-b, -b)
    coeff = mul(u[:2], factor) + mul(u[2:], factor) + mul(det(p, q), factor)
    scale = math.gcd(*coeff) * (1 if coeff[axis] > 0 else -1)
    return (axis, *(x//scale for x in coeff))


class Components:
    def __init__(self):
        self.parent = {}

    def root(self, i):
        while i != self.parent.setdefault(i, i):
            self.parent[i] = self.parent[self.parent[i]]
            i = self.parent[i]
        return i

    def join(self, i, j):
        self.parent[self.root(i)] = self.root(j)

    def labels(self, n):
        ids = {}
        return [ids.setdefault(self.root(i), len(ids)) for i in range(n)]


def read(path):
    if path.suffix == '.json':
        d = json.loads(path.read_text())
        return d['convex_cells'], d['center'], d['rotation_steps']
    cells = []
    for row in path.read_text().splitlines():
        if not row.strip():
            continue
        nums = list(map(int, row.split()))
        check(len(nums) % 4 == 0, 'incomplete coordinate')
        cells.append([nums[i:i+4]+[8] for i in range(0, len(nums), 4)])
    return cells, [0, 0, 0, 1, 4], 2


def verify(path):
    cells, center, steps = read(path)
    points = [center] + [v for cell in cells for v in cell]
    check(cells and type(steps) is int and steps in (1, 2), 'unsupported motion')
    check(all(len(v) == 5 and all(type(x) is int for x in v) and v[4] > 0
              for v in points), 'invalid coordinates')
    scale = math.lcm(*(v[4] for v in points))

    def lift(v):
        return tuple(x*(scale//v[4]) for x in v[:4])

    outer = [rotate((scale, 0, 0, 0), i) for i in range(5)]
    shift = sub(lift(center), rotate(lift(center), steps))
    edges = defaultdict(list)

    def add(poly, color, cell_id):
        for p, q in zip(poly, poly[1:]+poly[:1]):
            key = line(p, q)
            axis = key[0]
            direction = sign(sub(q, p)[axis:axis+2])
            edges[key].append((p, q, (direction, color, cell_id)))

    add(outer[::-1], -1, -1)
    for i, cell in enumerate(cells):
        poly = list(map(lift, cell))
        check(len(set(poly)) == len(poly) >= 3, 'repeated or missing vertex')
        # Each oriented edge supports the hull, which must have positive area.
        for p, q in zip(poly, poly[1:]+poly[:1]):
            sides = [sign(det(sub(q, p), sub(r, p))) for r in poly]
            check(min(sides) >= 0 and max(sides) > 0, f'not convex CCW: {i}')
        turned = [tuple(a+b for a, b in zip(rotate(p, steps), shift)) for p in poly]
        for color, image in enumerate((poly, turned)):
            add(image, color, i)
            add([mirror(p) for p in reversed(image)], color+2, i)

    # The clockwise outer boundary is included. Opposite incidences on each
    # atomic interval give zero boundary as an oriented chain. Winding numbers
    # then give multiplicity one inside and zero outside off the edges. Finite
    # closed full-dimensional polygons extend the cover to all boundary points.
    closed, interior = Components(), Components()
    vertices = {}
    sectors = defaultdict(Components)
    rays = defaultdict(list)
    cuts = lines = edge_count = 0
    for key, segments in edges.items():
        axis = key[0]
        events = defaultdict(set)
        for p, q, incidence in segments:
            events[p] ^= {incidence}
            events[q] ^= {incidence}
        ordered = sorted(events, key=cmp_to_key(lambda p, q: sign(sub(p, q)[axis:axis+2])))
        active = set()
        on_seam = used = False
        for p, q in zip(ordered, ordered[1:]):
            active ^= events[p]
            if not active:
                on_seam = False
                continue
            check(len(active) == 2 and sum(x[0] for x in active) == 0,
                  f'boundary mismatch at {p} to {q}')
            (_, c, i), (_, d, j) = sorted(active, key=lambda x: x[1])
            seam = 0 <= c < d
            if seam and not on_seam:
                cuts += 1
                used = True
            on_seam = seam
            if 0 not in (c, d):
                continue
            edge_count += 1
            # With positive-area convex cells and exact single coverage, a
            # vertex on another edge splits that line in the global sweep.
            # An edge joins interiors; a vertex alone joins only closed sets.
            for v in (p, q):
                for _, color, idx in active:
                    if color == 0:
                        closed.join(idx, vertices.setdefault(v, idx))
                if c == d:
                    interior.join(i, j)
                    sectors[v].join(i, j)
                else:
                    rays[v].append((i if c == 0 else j, key))
        lines += used
    # At one location, count each occupied non-straight sector separately.
    corners = locations = 0
    for v, boundary in rays.items():
        ends = defaultdict(list)
        for idx, key in boundary:
            ends[sectors[v].root(idx)].append(key)
        check(all(len(pair) == 2 for pair in ends.values()), 'unpaired boundary ray')
        turns = sum(a != b for a, b in ends.values())
        corners += turns
        locations += turns > 0
    cc, ec = closed.labels(len(cells)), interior.labels(len(cells))
    # Euler characteristic of the prototype as a finite planar cell complex.
    holes = len(set(cc)) - (len(vertices) - edge_count + len(cells))
    check(holes >= 0, 'invalid Euler characteristic')
    metrics = dict(cuts=cuts, lines=lines, closed=len(set(cc)), interior=len(set(ec)),
                   corners=corners, locations=locations, holes=holes, cells=len(cells))
    return metrics, cc, ec


if __name__ == '__main__':
    if not sys.argv[1:]:
        sys.exit('Supply one or more exact certificate files.')
    for arg in sys.argv[1:]:
        print(Path(arg).name, verify(Path(arg))[0])
