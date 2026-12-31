"""Exact checks and printed values for the recall capacities of gated linear attention."""
from __future__ import annotations

import math
from fractions import Fraction as F
from itertools import combinations, product

from ouropen_emit import Emitter


def coefficients(rho: F) -> tuple[F, F, F]:
    """Multiples of rd/log d in M_write, M_low, M_up at r = d^rho."""
    write = 1 / (3 * rho + 2)
    up = 1 / (2 * rho + 2 + min(rho, F(1)))
    penalty = rho if rho <= 1 else max(F(1), rho - 1)
    return write, 1 / (2 * rho + 2 + penalty), up


def tex(x: F) -> str:
    return f"{x.numerator}/{x.denominator}"


def scales(r: int, d: int) -> tuple[float, float, float]:
    q, logq = r * d, math.log(r * d)
    pen = math.log(r) if r <= d else max(math.log(d), math.log(r / d))
    return (q / (2 * logq + math.log(r)), q / (2 * logq + pen),
            q / (2 * logq + math.log(min(r, d))))


def outer(a, b):
    return [[x * y for y in b] for x in a]


def bilinear(a, m, b):
    return sum(a[i] * m[i][j] * b[j] for i in range(len(a)) for j in range(len(b)))


def d4_roots():
    """The 24 vectors (+-e_i +- e_j); divided by sqrt 2 they have the sphere's moments
    up to degree 5 in dimension 4."""
    roots = []
    for i, j in combinations(range(4), 2):
        for si, sj in product((1, -1), repeat=2):
            v = [0] * 4
            v[i], v[j] = si, sj
            roots.append(v)
    return roots


def steering_write() -> bool:
    """E[(v^T G k) v k^T] = G/(rd) for r = 3, d = 4 on the design of signed unit vectors."""
    r, d = 3, 4
    g = [[F(2 * i - 3 * j + 1, 7) for j in range(d)] for i in range(r)]
    total = [[F(0)] * d for _ in range(r)]
    count = 0
    for a, sa, b, sb in product(range(r), (1, -1), range(d), (1, -1)):
        v = [sa * int(i == a) for i in range(r)]
        k = [sb * int(j == b) for j in range(d)]
        c = bilinear(v, g, k)
        vk = outer(v, k)
        total = [[total[i][j] + c * vk[i][j] for j in range(d)] for i in range(r)]
        count += 1
    return all(total[i][j] / count == g[i][j] / (r * d) for i in range(r) for j in range(d))


def steering_erase() -> bool:
    """E[(d(d+2)/2 k^T K k - d/2 tr K) k k^T] = K for d = 4 on the 24 roots of D4."""
    d = 4
    kk = [[F((i + 1) * (j + 1) + (3 if i == j else 0) - 2 * (i + j), 5) for j in range(d)]
          for i in range(d)]
    trace = sum(kk[i][i] for i in range(d))
    total = [[F(0)] * d for _ in range(d)]
    roots = d4_roots()
    for k in roots:
        quad = bilinear(k, kk, k) / 2
        gate = F(d * (d + 2), 2) * quad - F(d, 2) * trace
        for i in range(d):
            for j in range(d):
                total[i][j] += gate * F(k[i] * k[j], 2)
    return all(total[i][j] / len(roots) == kk[i][j] for i in range(d) for j in range(d))


class Surd:
    """Numbers a + b sqrt2 + c sqrt3 + e sqrt6 with rational coefficients."""

    def __init__(self, a=0, b=0, c=0, e=0):
        self.x = tuple(F(t) for t in (a, b, c, e))

    def __add__(self, o):
        return Surd(*(p + q for p, q in zip(self.x, o.x)))

    def __sub__(self, o):
        return Surd(*(p - q for p, q in zip(self.x, o.x)))

    def __mul__(self, o):
        a, b, c, e = self.x
        p, q, s, t = o.x
        return Surd(a * p + 2 * b * q + 3 * c * s + 6 * e * t,
                    a * q + b * p + 3 * (c * t + e * s),
                    a * s + c * p + 2 * (b * t + e * q),
                    a * t + e * p + b * s + c * q)

    def __float__(self):
        a, b, c, e = map(float, self.x)
        return a + b * math.sqrt(2) + c * math.sqrt(3) + e * math.sqrt(6)


def three_items() -> tuple[Surd, float]:
    """First item's margin after two steps and the smallest margin after three."""
    zero, half = Surd(), F(1, 2)
    keys = [(Surd(1), zero), (Surd(half), Surd(c=half)), (Surd(half), Surd(c=-half))]
    vals = [(Surd(1), zero), (zero, Surd(1)), (Surd(b=half), Surd(b=-half))]
    writes = [Surd(1), Surd(F(11, 5)), Surd(half)]

    def dot(a, b):
        return a[0] * b[0] + a[1] * b[1]

    def read(steps, i, j):
        total = zero
        for s in range(steps):
            total = total + writes[s] * dot(vals[j], vals[s]) * dot(keys[s], keys[i])
        return total

    early = read(2, 0, 0) - read(2, 0, 1)
    margins = [float(read(3, i, i) - read(3, i, j))
               for i in range(3) for j in range(3) if i != j]
    return early, min(margins)


def needed_log(c: float) -> float:
    """Larger root of c L / 8 = log 4 + 7 log L; 2 L^6 A_1 <= 1 fails below it."""
    def gap(x):
        return c * x / 8 - math.log(4) - 7 * math.log(x)

    lo, hi = 56 / c, 1e12  # gap decreases up to 56/c and increases after it
    assert gap(math.log(4)) < 0 and gap(lo) < 0 < gap(hi)
    for _ in range(200):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if gap(mid) < 0 else (lo, mid)
    return lo


def main() -> None:
    em = Emitter()
    for rho in (F(1, 2), F(1), F(3, 2), F(2), F(3), F(4)):
        write, low, up = coefficients(rho)
        em.check(f"order_{rho}", write <= low <= up and (low == up) == (rho <= 2))
        em.check(f"gain_{rho}", (up / write > 1) == (rho > 1) and (low / write > 1) == (rho > 1))
        if rho >= 1:
            em.check(f"curve_{rho}", up / write == (3 * rho + 2) / (2 * rho + 3))
    write, low, up = coefficients(F(3))
    em.emit("lo_three", low / write, tex=tex(low / write), note="M_low/M_write at rho = 3")
    em.emit("hi_three", up / write, tex=tex(up / write), note="M_up/M_write at rho = 3")
    em.check("peak", (3 * F(2) + 2) / (2 * F(2) + 3) == F(8, 7))

    d = 1024
    write, low, up = scales(d * d, d)
    em.check("quadratic_boundary", math.isclose(low, up) and math.isclose(up / write, 8 / 7))
    em.emit("mw_million", write / 1e6, fmt=".1f", note="M_write in millions at d=1024, r=d^2")
    em.emit("mup_million", up / 1e6, fmt=".1f", note="M_up in millions at d=1024, r=d^2")

    ratio = 4 / (3 * math.log(2))
    em.check("ceiling_factor", 1.923 < ratio < 1.924)

    em.check("steering_write", steering_write())
    em.check("steering_erase", steering_erase())

    early, margin = three_items()
    em.check("example_early_loss", early.x == (F(-1, 10), 0, 0, 0))
    em.check("example_recall", margin > 0)
    em.emit("ex_loss", -float(early), fmt=".1f", note="Item 1 loses to item 2 by this after two steps")
    em.emit("ex_margin", margin, fmt=".3f", note="Smallest margin after three steps")

    c_max = (0.5 / 100) ** 2 / 2
    em.emit("c_max", c_max, fmt=".7f", note="Largest c allowed by delta <= 1/2")
    need = needed_log(c_max)
    em.emit("logq_need", math.floor(need / 1e6) * 1e6, fmt=",.0f",
            tex=f"{math.floor(need / 1e6)}\\cdot10^6",
            note="Lower bound on log(rd) needed for 2 L^6 A_1 <= 1")
    em.save()


if __name__ == "__main__":
    main()
