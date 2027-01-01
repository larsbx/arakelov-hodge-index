#!/usr/bin/env python3
"""Exact rational Schur certificate for the logarithmic-energy comparison.

The enclosure is for the comparison form. Its transfer to the strip form
is a separate proof.
This program encloses the regular kernel by a polynomial, then evaluates
the projected moment matrix and the full joint response Gram exactly.
"""
import argparse
from fractions import Fraction as Q
from math import comb, factorial, isqrt

B = Q(7, 10)
D = B / 2
COUNT = 33
POTENTIAL_TERMS = 12
CONSTANT = Q(-13655, 10000)
EDGE = Q(49, 50)
PRIME = Q(491, 1000)
ALPHA = Q(1, 10)
KERNEL_ERROR = Q(1, 10**6)
RESERVE = Q(1, 100000)
ROUNDING = 2**42
KERNEL = tuple(map(Q, ("7/4", "1/48", "9/32", "-7/11520", "1/512",
                       "31/1935360", "23/61440", "-127/309657600",
                       "-153/4587520", "73/7007109120", "16843/4954521600")))


def add(f, g):
    result = [Q(0)] * max(len(f), len(g))
    for i, value in enumerate(f):
        result[i] += value
    for i, value in enumerate(g):
        result[i] += value
    return result


def scale(c, f):
    return [c * value for value in f]


def product(f, g):
    result = [Q(0)] * (len(f) + len(g) - 1)
    for i, u in enumerate(f):
        for j, v in enumerate(g):
            if u and v:
                result[i+j] += u * v
    return result


def integrate(f, a, b):
    return sum(value * (b**(i+1)-a**(i+1)) / (i+1)
               for i, value in enumerate(f) if value)


def log_bounds(x, count):
    z = (x - 1) / (x + 1)
    assert 0 <= z < 1
    lower = 2 * sum(z**(2*k+1) / (2*k+1) for k in range(count))
    return lower, lower + 2*z**(2*count+1) / ((2*count+1)*(1-z*z))


def harmonic(n):
    return sum(Q(1, k) for k in range(1, n+1))


def certify_constants():
    log2lo, log2hi = log_bounds(Q(2), 15)
    assert B - log2lo < D * (1-EDGE)
    assert log2hi**2 <= 2*PRIME**2
    # H_n-log(n+1/2) is an upper bound for gamma, by midpoint convexity.
    gamma_upper = harmonic(32) - 5*log2lo - log_bounds(Q(65, 64), 6)[0]
    logpi_b_upper = log_bounds(Q(3141593, 10**6)*B, 16)[1]
    assert CONSTANT + B*KERNEL_ERROR <= -gamma_upper-logpi_b_upper
    certify_high_moments()

    # A=sinh(x)/x, C=2*cosh(x/2), E=(exp(x/2)-1)/x, F=(A-1)/x.
    # Certify 2*A*(true kernel - model) by a polynomial residual and
    # exponential Taylor remainders. A>=1 on the nonnegative axis.
    a = [Q(1, factorial(j+1)) if j % 2 == 0 else Q(0) for j in range(13)]
    c = [Q(2, 2**j*factorial(j)) if j % 2 == 0 else Q(0) for j in range(13)]
    e = [Q(1, 2**(j+1)*factorial(j+1)) for j in range(13)]
    f = a[1:]
    poly = add(add(scale(2, product(a, add(c, scale(-1, KERNEL)))), scale(-1, e)), f)
    norm = lambda coeffs: sum(abs(v)*B**i for i, v in enumerate(coeffs))
    # For |x| <= 7/10 the tail after degree 13 is bounded by twice
    # the first omitted term, by geometric comparison of successive terms.
    symerr = 2*B**13/factorial(14)
    asymerr = 2*B**12/factorial(14)
    cosherr = 4*(B/2)**14/factorial(14)
    experi = 2*(B/2)**13/(2*factorial(14))
    assert norm(a) + symerr <= 2
    assert norm(poly)+2*symerr*(norm(c)+norm(KERNEL))+4*cosherr+experi+asymerr <= 2*KERNEL_ERROR
    assert norm(add(KERNEL, [-Q(7, 4)])) <= Q(3, 10)


def certify_high_moments():
    degree = (COUNT-1)//2
    # For 0<=z<=1 the coefficients certify
    # (1-z)*(sum c_j*z^j)^2 <= 1.
    c = [Q(comb(2*j, j), 4**j) for j in range(degree+1)]
    square = product(c, c)
    lower = add([1], add(scale(-1, square), [0]+square))
    assert all(value >= 0 for value in lower)
    p = [Q(0)]*(2*degree+1)
    for j, value in enumerate(c):
        for k in range(j+1):
            p[2*k] += value*comb(j, k)*(-1)**k

    def half_row(z):
        return (integrate(p, 0, (1+z)/2)+integrate(p, 0, (1-z)/2))/2

    def potential(z):
        return CONSTANT+sum(z**(2*k)/(2*k) for k in range(1, POTENTIAL_TERMS+1))

    # half_row decreases and potential increases on the positive half.
    # Apply each at the conservative endpoint. Include the first-return
    # edge in the grid so the rational guard is charged exactly there.
    grid = sorted({Q(j, 100) for j in range(101)} | {EDGE})
    assert all(half_row(hi)+potential(lo)-(PRIME if hi>EDGE else 0)-Q(3, 10)*B >= ALPHA
               for lo, hi in zip(grid, grid[1:]))


def legendre(n):
    values = [[Q(1)], [Q(0), Q(1)]]
    for j in range(1, n-1):
        values.append(add(scale(Q(2*j+1, j+1), [0]+values[j]),
                          scale(-Q(j, j+1), values[j-1])))
    return values[:n]


def certify_lifts(polys, mass):
    """Check spanning, orthogonality and the singular response over Q."""
    for j, p in enumerate(polys):
        assert len(p) == j+1 and p[j] != 0
        for i in range(j+1):
            inner = D*integrate(product(p, polys[i]), -1, 1)
            assert inner == (mass[i] if i == j else 0)
        # Integral of (z^n-s^n)/|z-s| on [-1,1], for each coefficient.
        response = [Q(0)] * len(p)
        for n, c in enumerate(p):
            for k in range(n):
                response[n] += 2*c/(k+1)
                response[n-1-k] -= c*(1+(-1)**(k+1))/(k+1)
        assert response == scale(2*harmonic(j), p)


def kernel_response(p):
    """h*integral_{-1}^1 K(h*|t-s|)*p(s) ds, as a polynomial in t."""
    result = [Q(0)] * (len(p)+len(KERNEL))
    for n, k in enumerate(KERNEL):
        for l in range(n+1):
            factor = D**(n+1)*k*comb(n, l)*(-1)**l
            for j, v in enumerate(p):
                m = l+j+1
                result[n-l+m] += factor*v*(1-(-1)**n)/m
                result[n-l] += factor*v*((-1)**n-(-1)**m)/m
    return result


def matrix():
    polys = legendre(COUNT)
    mass = [B/(2*j+1) for j in range(COUNT)]
    certify_lifts(polys, mass)
    weight = [CONSTANT] + [Q(1, i) if i % 2 == 0 else Q(0)
                            for i in range(1, 2*POTENTIAL_TERMS+1)]
    cells = [(Q(-1), -EDGE), (-EDGE, EDGE), (EDGE, Q(1))]
    model = [add(product(weight, p), kernel_response(p)) for p in polys]
    responses = [[add(v, scale(-PRIME, p)) if k != 1 else v
                  for p, v in zip(polys, model)] for k in range(3)]
    low = [[D*sum(integrate(product(p, resp[j]), a, b)
                  for (a, b), resp in zip(cells, responses))
            for j in range(COUNT)] for p in polys]
    projected = []
    for j in range(COUNT):
        p = [Q(0)]
        for i in range(COUNT):
            p = add(p, scale(low[i][j]/mass[i], polys[i]))
        projected.append(p)
    residual = [[add(resp[j], scale(-1, projected[j])) for j in range(COUNT)]
                for resp in responses]
    gram = [[D*sum(integrate(product(resp[i], resp[j]), a, b)
                   for (a, b), resp in zip(cells, residual)) for j in range(COUNT)]
            for i in range(COUNT)]
    reduced = [[low[i][j] + (mass[i]*harmonic(i) if i == j else 0) - gram[i][j]/ALPHA
                for j in range(COUNT)] for i in range(COUNT)]
    assert reduced == [list(row) for row in zip(*reduced)]
    return reduced


def floor_dyadic(q):
    return Q((q.numerator*ROUNDING)//q.denominator, ROUNDING)


def ceil_dyadic(q):
    return -floor_dyadic(-q)


def factor(a):
    """A rational LDL decomposition followed by dyadic square root floors."""
    n = len(a)
    l = [[Q(int(i == j)) for j in range(n)] for i in range(n)]
    d = [Q(0)] * n
    for j in range(n):
        d[j] = a[j][j] - RESERVE - sum(l[j][k]**2*d[k] for k in range(j))
        assert d[j] > 0
        for i in range(j+1, n):
            l[i][j] = (a[i][j] - sum(l[i][k]*l[j][k]*d[k] for k in range(j)))/d[j]
    roots = [Q(isqrt((v.numerator*ROUNDING**2)//v.denominator), ROUNDING) for v in d]
    return [[floor_dyadic(roots[i]*l[j][i]) for j in range(n)] for i in range(n)]


def certificate(a):
    n = len(a)
    center = [[floor_dyadic(x) for x in row] for row in a]
    radii = [[ceil_dyadic(abs(a[i][j]-center[i][j])) for j in range(n)]
             for i in range(n)]
    b = factor(center)
    cost = [[abs(center[i][j] - sum(b[k][i]*b[k][j] for k in range(n))
                 - (RESERVE if i == j else 0)) + radii[i][j]
             for j in range(n)] for i in range(n)]
    assert all(sum(cost[i])+sum(cost[j][i] for j in range(n)) <= 2*RESERVE
               for i in range(n))
    return center, radii, b


def lean_matrix(a):
    return "!![" + ";\n  ".join(", ".join(str(q) for q in row) for row in a) + "]"


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    certify_constants()
    a = matrix()
    even, odd = tuple(range(0, COUNT, 2)), tuple(range(1, COUNT, 2))
    assert all(a[i][j] == 0 and a[j][i] == 0 for i in even for j in odd)
    blocks = [(name, len(indices), certificate([[a[i][j] for j in indices] for i in indices]))
              for name, indices in (("even", even), ("odd", odd))]
    if args.lean:
        print("import ArakelovHodge.GramBox\n\nopen Matrix\nopen WeilF1\n")
        print("/-! Generated arithmetic witnesses for the logarithmic comparison. -/\n")
        print("namespace WeilF1.FirstReturnArithmetic\n")
        for block, dim, matrices in blocks:
            print(f"namespace {block.capitalize()}\n")
            for name, value in zip(("center", "radii", "factor"), matrices):
                print(f"def {name} : GramBox.Mat {dim} := {lean_matrix(value)}\n")
            print(f"def reserve : Fin {dim} → ℚ := fun _ => {RESERVE}\n")
            print("set_option maxHeartbeats 6000000 in")
            print("set_option maxRecDepth 4096 in")
            print("theorem replay : GramBox.check center radii factor reserve = true := by decide +kernel\n")
            print(f"end {block.capitalize()}\n")
        print("end WeilF1.FirstReturnArithmetic")
    else:
        print(f"Exact {COUNT}-moment even/odd Gram certificates accepted with reserve {RESERVE}")


if __name__ == "__main__":
    main()
