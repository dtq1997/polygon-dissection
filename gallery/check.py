"""Check the directed boundary of each coordinate file. Python 3.10+, standard library.

At every endpoint and on each line through it, the number of directed
segments starting there must equal the number ending there. This handles
partial overlaps without a mesh or a tolerance. The frame is subtracted.
The input supplies oriented polygonal loops, including any holes. This
checks their boundary identity, not simplicity or the rendered SVGs.
"""
# ORACLE_SOURCE: regular n-gon boundary constructed from the first vertex
# ORACLE_INDEPENDENCE: independent
# CLAIM: zero residual directed boundary for each listed finite instance
# METHOD: integer polynomial remainders modulo the cyclotomic polynomial
# TEETH: omit the last whole copy in each instance

from collections import Counter, defaultdict
from functools import lru_cache
from pathlib import Path
import json
import runpy
import sys


@lru_cache(None)
def cyclotomic(n):
    """Divide X^n - 1 by the monic polynomials for the proper divisors."""
    p = [-1] + [0] * (n - 1) + [1]
    for d in range(1, n):
        if n % d:
            continue
        q = cyclotomic(d)
        result = [0] * (len(p) - len(q) + 1)
        for i in reversed(range(len(result))):
            result[i] = p[i + len(q) - 1]
            for j, coeff in enumerate(q):
                p[i + j] -= result[i] * coeff
        if any(p):
            raise ArithmeticError("Nonzero remainder")
        p = result
    return tuple(p)


class Plane:
    """A sparse list of [power, coefficient] pairs denotes a complex number."""
    def __init__(self, n):
        self.n = n
        self.phi = cyclotomic(n)
        self.tail = [(j, c) for j, c in enumerate(self.phi[:-1]) if c]

    def reduce(self, terms):
        p = [0] * self.n
        for i, c in terms:
            p[i % self.n] += c
        degree = len(self.phi) - 1
        for i in range(self.n - 1, degree - 1, -1):
            if p[i]:
                for j, c in self.tail:
                    p[i - degree + j] -= p[i] * c
        return tuple((i, c) for i, c in enumerate(p[:degree]) if c)

    def image(self, point, motion):
        j, reflect, sign, offset = motion
        turn = -1 if reflect else 1
        return self.reduce(offset + [(j + turn * i, sign * c) for i, c in point])

    def parallel(self, u, v):
        # u conj(v) - conj(u) v = 0 detects precisely parallel directions.
        product = [(i - j, a * b) for i, a in u for j, b in v]
        return not self.reduce(product + [(-i, -a) for i, a in product])


def add_loop(edges, loop, weight):
    for a, b in zip(loop, loop[1:] + loop[:1]):
        if a == b:
            raise ValueError("Zero length edge")
        if a < b:
            edges[a, b] += weight
        else:
            edges[b, a] -= weight


def balanced(plane, edges):
    jumps = defaultdict(dict)
    for (a, b), count in edges.items():
        if not count:
            continue
        direction = plane.reduce(list(a) + [(i, -c) for i, c in b])
        for x, weight in ((a, count), (b, -count)):
            lines = jumps[x]
            key = next((d for d in lines if plane.parallel(d, direction)), direction)
            lines[key] = lines.get(key, 0) + weight
    return not any(v for lines in jumps.values() for v in lines.values())


def check(path):
    data = json.loads(path.read_text())
    n, k = data['n'], data['k']
    moves = data['motions']
    if n < 3 or k < 2 or k != len(moves):
        raise ValueError("Invalid number of sides or copies")
    plane = Plane(n)
    frame = [plane.image(data['first_vertex'], (i, 0, 1, [])) for i in range(n)]
    edges = Counter()
    add_loop(edges, frame, -1)
    for index, motion in enumerate(moves):
        if index == k - 1 and balanced(plane, edges):
            raise ValueError("Omitted copy was not detected")
        if motion[1] not in (0, 1) or motion[2] not in (-1, 1):
            raise ValueError("Invalid isometry")
        for loop in data['loops']:
            image = [plane.image(p, motion) for p in loop]
            add_loop(edges, image, -1 if motion[1] else 1)
    if not balanced(plane, edges):
        raise ValueError(f"Unmatched boundary in {path}")
    print(f"{n:2d} {k:3d}  {path.stem}: boundary cancels, omitted copy detected")


if __name__ == '__main__':
    root = Path(__file__).resolve().parent
    # These files encode whole families. Each comes with its own controls.
    # Only dispatch to fixed, checked-in scripts, never a user-supplied path.
    families = {
        root / '36-3/paths.json': root / '36-3/check_paths.py',
        root / '42-21/wheel.json': root / '42-21/check_wheel.py',
        root / '56-7/paths.json': root / '56-7/check_paths.py',
        root / '60-5/paths.json': root / '60-5/check_paths.py',
    }
    files = [Path(p) for p in sys.argv[1:]] or sorted(root.glob('*/*.json'))
    if not files:
        raise SystemExit("No coordinate files found")
    for filename in files:
        checker = families.get(filename.resolve())
        if checker is None:
            check(filename)
        else:
            runpy.run_path(str(checker), run_name='__main__')
