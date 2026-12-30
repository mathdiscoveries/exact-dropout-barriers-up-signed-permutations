"""Numbers of the paper: rank losses, thresholds and barrier heights.

The table concerns two hidden layers with d = n_1 = n_2 = 4 and
a_1 = a_2 = 2. Rational arithmetic gives the rank losses and
thresholds and checks both edge excess identities and the identity
after substitution for k = 3. Floating-point bisection finds the
critical parameter and allocation for the middle barrier. Evaluating
the gain there gives its height by subtraction from d. As a test of
the crossing bound, the gain of random lists on the hyperplane of the
rank test is compared with d - H_k. No proof depends on the floating
point values.
"""
from fractions import Fraction as Q
from math import prod, sqrt
import random

from ouropen_emit import Emitter


def gain(x, a):
    """f(x), the product of x_j / (x_j + a_j)."""
    return prod(u / (u + v) for u, v in zip(x, a))


def rank_loss(d, n, a, r):
    return d - r * gain([Q(w) / r for w in n], a)


def threshold(n, a, k):
    """B_k, the sum of a_j / (2 n_j / k + a_j)."""
    return sum(Q(v) / (Q(2 * w, k) + v) for w, v in zip(n, a))


def allocation(n, a, k, z):
    """The solution (b, t) of the allocation equations at z."""
    m, b, t = k - 1, [], []
    for w, v in zip(n, a):
        lo, hi = 0.0, w / k
        for _ in range(80):
            x = (lo + hi) / 2
            y = (w - x) / m
            if x * (x + v) < z * y * (y + v):
                lo = x
            else:
                hi = x
        t.append(hi)
        b.append((w - hi) / m)
    return b, t


def critical(n, a, k):
    """Approximate z_k for examples bracketed by [1e-9, 1 - 1e-6].

    The condition B_k < 1 alone does not guarantee this bracket.
    """
    # f(t) < z f(b) below z_k, and f(t) > z f(b) between z_k and 1.
    lo, hi = 1e-9, 1 - 1e-6
    for _ in range(80):
        z = (lo + hi) / 2
        b, t = allocation(n, a, k, z)
        if gain(t, a) < z * gain(b, a):
            lo = z
        else:
            hi = z
    return hi


def barrier(d, n, a, k):
    if threshold(n, a, k) >= 1:
        return float(rank_loss(d, n, a, k))
    b, t = allocation(n, a, k, critical(n, a, k))
    return d - (k - 1) * gain(b, a) - gain(t, a)


def edge_two(x):
    """The gain between ranks one and two in the example."""
    return ((4 - x) / (6 - x))**2 + (x / (x + 2))**2


def edge_three(x):
    """The gain between ranks two and three in the example."""
    return 2 * ((4 - x) / (8 - x))**2 + (x / (x + 2))**2


def identities():
    """Check both excess formulas and the substitution at twelve points each."""
    two = all(
        edge_two(x) - Q(7, 16) == (5 * x * x - 20 * x + 4)**2 /
        (16 * (x - 6)**2 * (x + 2)**2)
        for x in (Q(i, 7) for i in range(12)))
    three = all(
        edge_three(x) - Q(7, 16) ==
        (41 * x**4 - 300 * x**3 + 612 * x**2 - 320 * x + 256) /
        (16 * (x - 8)**2 * (x + 2)**2)
        for x in (Q(i, 7) for i in range(12)))
    shift = all(
        (41 * x**4 - 300 * x**3 + 612 * x**2 - 320 * x + 256) * (1 + u)**4
        == Q(64, 81) * (425 * u**4 + 1530 * u**3 + 1701 * u**2 + 756 * u +
                        324)
        for u in (Q(i, 3) for i in range(12))
        for x in [4 * u / (3 * (1 + u))])
    return two and three and shift


def random_lists(d, n, a, k, height, wanted=2000):
    """Lists on the test hyperplane never have gain above d - H_k.

    The k-th column is drawn on the hyperplane. Each layer divides the
    rest of its budget at random among the k - 1 larger columns.
    """
    b, t = allocation(n, a, k, critical(n, a, k))
    p = [gain(t, a) * v / (u * (u + v)) for u, v in zip(t, a)]
    cost = sum(u * v for u, v in zip(p, t))
    rng = random.Random(7)
    best, found = 0.0, 0
    for _ in range(400 * wanted):
        w = [u * rng.uniform(.5, 1.5) for u in t]
        s = cost / sum(u * v for u, v in zip(p, w))
        x = [s * u for u in w]
        if any(k * u > v for u, v in zip(x, n)):
            continue
        cols = [[] for _ in range(k - 1)]
        for u, v in zip(x, n):
            cuts = sorted((rng.random() for _ in cols), reverse=True)
            for c, share in zip(cols, cuts):
                c.append(u + (v - k * u) * share / sum(cuts))
        best = max(best, sum(gain(c, a) for c in cols) + gain(x, a))
        found += 1
        if found == wanted:
            return best <= d - height + 1e-9
    raise ValueError('too few lists on the hyperplane')


D, N, A = 4, (4, 4), (2, 2)
NAMES = {1: 'One', 2: 'Two', 3: 'Three', 4: 'Four'}


def fraction(q):
    return f'{q.numerator}/{q.denominator}'


if __name__ == '__main__':
    out = Emitter()
    levels = {r: rank_loss(D, N, A, r) for r in NAMES}
    heights = {k: barrier(D, N, A, k) for k in (2, 3, 4)}
    root = 2 - 4 / sqrt(5)
    out.check('exact identities', identities())
    out.check('gain at the third edge endpoint',
              edge_three(Q(4, 3)) - Q(7, 16) == Q(17, 400))
    out.check('height at two', abs(heights[2] - 57 / 16) < 1e-9)
    out.check('allocation at two',
              abs(allocation(N, A, 2, critical(N, A, 2))[1][0] - root)
              < 1e-6)
    out.check('height at four', heights[4] == float(levels[4]))
    out.check('endpoint loss',
              4 - (1 - Q(1, 100)) * Q(4, 9) == Q(89, 25))
    out.check('family gap', levels[1] == levels[4]
              and Q(57, 16) - levels[1] == Q(1, 144))
    out.check('rescaled gap', Q(57, 16) - Q(89, 25) == Q(1, 400))
    out.check('order', max(heights.values()) == heights[2]
              and Q(89, 25) < Q(57, 16))
    out.check('hyperplane bound', all(
        random_lists(D, N, A, k, heights[k]) for k in (2, 3)))
    out.check('unequal layers', random_lists(
        5, (6, 7, 9), (.3, .5, .2), 3,
        barrier(5, (6, 7, 9), (Q(3, 10), Q(1, 2), Q(1, 5)), 3)))
    for r, name in NAMES.items():
        out.emit('R' + name, f'{float(levels[r]):.4f}')
        out.emit('Rx' + name, fraction(levels[r]))
    for k in (2, 3, 4):
        out.emit('H' + NAMES[k], f'{heights[k]:.4f}')
        out.emit('Bx' + NAMES[k], fraction(threshold(N, A, k))
                 if threshold(N, A, k) != 1 else '1')
    out.save()
