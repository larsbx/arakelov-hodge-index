#!/usr/bin/env python3
"""Independent exact integration of the 33 response columns.

Read the Lean witnesses as data. No import of the certificate generator,
floating point quadrature, numerical differentiation or fitted tolerance.
Run from the repository root. This is an external arithmetic replay.
"""
from fractions import Fraction as Q
from functools import cache
from math import comb, factorial, lcm
from pathlib import Path
import re

D = Q(7, 20)
EDGE = Q(49, 50)
PRIME = Q(491, 1000)
ALPHA = Q(1, 10)
N = 33
DEG = N - 1 + 24
K = [Q(x) for x in ("7/4", "1/48", "9/32", "-7/11520", "1/512",
                    "31/1935360", "23/61440", "-127/309657600",
                    "-153/4587520", "73/7007109120", "16843/4954521600")]
ROOT = Path("ArakelovHodge")
DATA = (ROOT / "FirstReturnArithmetic.lean").read_text()


def require(test, msg):
    if not test:
        raise ValueError(msg)


def box(name, key, size):
    part = DATA.split(f"namespace {name}\n", 1)[1].split(f"end {name}", 1)[0]
    literal = part.split(f"def {key} : GramBox.Mat {size} := !![", 1)[1].split("]", 1)[0]
    rows = [[Q(x.strip()) for x in row.split(",")] for row in literal.split(";")]
    require(len(rows) == size and all(len(row) == size for row in rows), "box shape")
    return rows


def basis(n):
    # Rodrigues, differentiated coefficient by coefficient.
    return {2*k-n: Q((-1)**(n-k)*comb(n, k)*comb(2*k, n), 2**n)
            for k in range((n+1)//2, n+1)}


@cache
def moment(n, edge_only):
    # Physical dt = D dz. Both edges are included by reflection.
    return D * (1 + (-1)**n) * (1 - (EDGE**(n+1) if edge_only else 0)) / (n+1)


def inner(p, q, edge_only=False):
    return sum(u * sum(v*moment(i+j, edge_only) for j, v in q.items())
               for i, u in p.items())


def singular(p):
    # Half of monomial_response on [-1,1], including all lower powers.
    out = [Q(0)] * N
    for n, v in p.items():
        for k in range(1, n+1):
            out[n] += v/k
            if k % 2 == 0:
                out[n-k] -= v/k
    return {i: v for i, v in enumerate(out) if v}


@cache
def kernel_monomial(j):
    # Split at z and substitute s = z ± u. Integrate u from 0 to
    # 1 ∓ z. This expansion is in powers of u, unlike the generator.
    out = [Q(0)] * (DEG+1)
    for n, k in enumerate(K):
        for l in range(j+1):
            m = n+l+1
            c = k * D**(n+1) * comb(j, l) / m
            for r in range(l % 2, m+1, 2):
                out[j-l+r] += 2 * (-1)**r * comb(m, r) * c
    return {i: v for i, v in enumerate(out) if v}


def response(p):
    # Include the singular part in the projection. It must cancel
    # entirely from the residual, without using a harmonic diagonal.
    out = [Q(0)] * (DEG+1)
    for i, v in singular(p).items():
        out[i] += v
    for j, v in p.items():
        out[j] -= Q(13655, 10000)*v
        for n in range(2, 25, 2):
            out[j+n] += v/n
        for n, a in kernel_monomial(j).items():
            out[n] += a*v
    return {i: v for i, v in enumerate(out) if v}


def combine(p, scale, q):
    """p + scale*q with sparse coefficients."""
    out = dict(p)
    for i, v in q.items():
        out[i] = out.get(i, Q(0)) + scale*v
    return {i: v for i, v in out.items() if v}


def product(p, q):
    out = {}
    for i, a in p.items():
        for j, b in q.items():
            out[i+j] = out.get(i+j, Q(0)) + a*b
    return out


@cache
def cell_power(a, b, j):
    # Same physical endpoints and Jacobian as FirstReturnCells.cellQ.
    return D * ((b/D-1)**(j+1) - (a/D-1)**(j+1)) / (j+1)


def cell(a, b, coefficients):
    return sum(c * cell_power(a, b, j) for j, c in coefficients.items())


def cell_value(p, q, residual, i, j):
    def density(k):
        return combine(product(p[i], q[k][j]), -1/ALPHA,
                       product(residual[k][i], residual[k][j]))
    edge, middle = density(0), density(1)
    a, b = Q(7, 1000), Q(693, 1000)
    return cell(Q(0), a, edge) + cell(a, b, middle) + cell(b, 2*D, edge)


def column_source(basis_rows, response_rows, projections):
    """Reproduce all four integer tables in N6Data from the exact witness."""
    scale = lcm(1000 * 2**32, *(c.denominator
        for table in (basis_rows, response_rows, projections)
        for row in table for c in row.values()))
    weights = 20 * 50**113 * lcm(*range(1, 114))
    charges = [{i: PRIME*c for i, c in p.items()} for p in basis_rows]

    def encode(row):
        values = [row.get(i, 0)*scale for i in range(max(row)+1)]
        require(all(v.denominator == 1 for v in values), "nonintegral coefficient")
        return "[" + ", ".join(map(str, values)) + "]"

    source = ("import Mathlib.Data.Int.Basic\nset_option maxHeartbeats 2000000\n"
              "set_option maxRecDepth 8192\nnamespace WeilF1.LogarithmicMoments.Table\n"
              f"def den : ℤ := {scale}\ndef wd : ℤ := {weights}\n")
    for name, rows in (("basis", basis_rows), ("charge", charges),
                       ("response", response_rows), ("project", projections)):
        source += f"def {name} : List (List ℤ) := [\n  " + ",\n  ".join(map(encode, rows)) + "]\n"
    return source + "end WeilF1.LogarithmicMoments.Table\n"


def run():
    model = (ROOT / "FirstReturnKernel.lean").read_text()
    coeff = re.search(r"def model .*?evaluate \[(.*?)\] x", model).group(1)
    require([Q(c.strip()) for c in coeff.split(",")] == K, "kernel changed")
    P = [basis(n) for n in range(N)]
    M = [inner(p, p) for p in P]
    R = [response(p) for p in P]
    for i, p in enumerate(P):
        require(p[i] and M[i] == 2*D/(2*i+1), "basis normalization")
        require(all(inner(p, q) == 0 for q in P[:i]), "orthogonality")
        require(all(k % 2 == i % 2 for k in R[i]), "response parity")
    A = [[inner(p, r) - PRIME*inner(p, q, True) for q, r in zip(P, R)] for p in P]
    require(A == list(map(list, zip(*A))), "asymmetric lift form")
    responses = [[combine(r, -PRIME, p) for r, p in zip(R, P)], R]
    projected_columns = []
    for j in range(N):
        pj = {}
        for i, p in enumerate(P):
            pj = combine(pj, A[i][j]/M[i], p)
        projected_columns.append(pj)
    columns = column_source(P, R, projected_columns).encode()
    require(columns == (ROOT / "N6Data.lean").read_bytes(), "column witness drift")
    print(f"{len(columns)} column source bytes, four integer tables reproduced")
    residuals = [[combine(q, -1, proj) for q, proj in zip(row, projected_columns)]
                 for row in responses]
    for name, parity in (("Even", 0), ("Odd", 1)):
        idx = range(parity, N, 2)
        C, E = (box(name, key, len(idx)) for key in ("center", "radii"))
        require(C == list(map(list, zip(*C))) and E == list(map(list, zip(*E))),
                "asymmetric enclosure")
        source = (ROOT / f"FirstReturnExact{name}.lean").read_text()
        triangular = source.split("List (List ℚ) :=", 1)[1].split("def exactQ", 1)[0]
        values = [Q(v) for v in re.findall(r"-?\d+/\d+", triangular)]
        require(len(values) == len(idx)*(len(idx)+1)//2, "triangle shape")
        pos = 0
        for a, i in enumerate(idx):
            for b, j in enumerate(idx):
                if j < i:
                    continue
                raw = (inner(R[i], R[j]) - PRIME*(inner(P[i], R[j], True)
                       + inner(R[i], P[j], True)) + PRIME**2*inner(P[i], P[j], True))
                projected = sum(A[k][i]*A[k][j]/M[k] for k in idx)
                residual = raw - projected
                if i == j:
                    require(residual >= 0, "negative squared norm")
                exact = A[i][j] - residual/ALPHA
                require(cell_value(P, responses, residuals, i, j) == exact,
                        (name, i, j, "physical cell witness"))
                require(values[pos] == exact, (name, i, j, "exact entry"))
                pos += 1
                require(0 <= E[a][b] <= Q(1, 2**42), "precision")
                require(abs(exact-C[a][b]) <= E[a][b], (name, i, j, "enclosure"))
                if a == b == 0:
                    require(abs(exact-C[a][b]-3*Q(1, 2**42)) > E[a][b], "mutation")
        print(f"{name} {len(idx)}x{len(idx)} enclosed, shifted center rejected, "
              f"{pos} exact entries, {len(source.encode())} exact source bytes")
    require(all(A[i][j] == 0 for i in range(0, N, 2) for j in range(1, N, 2)),
            "mixed parity")
    print(f"{N} columns, 545 same-parity entries by symmetry, 544 mixed zeros by parity")
    print(f"fixed witness, 42 bits, gap {ALPHA}, {len(DATA.encode())} witness source bytes")


if __name__ == "__main__":
    run()
