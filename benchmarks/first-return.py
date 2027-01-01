#!/usr/bin/env python3
"""Compare exact rational allowances for the actual first-prime response.

The two C¹ profiles are 16*s²*(1-s)² and (2*s-1) times that profile,
with s=t/width and zero extension off [0,width]. Rational log brackets
come from Mathlib's log_two_gt_d9 and log_two_lt_d9.
"""
from fractions import Fraction as Q
from math import comb
import csv
import sys


LOG_LO = Q("0.6931471803")
LOG_HI = Q("0.6931471808")
WIDTHS = (Q(69, 100), Q(693, 1000), Q(694, 1000), Q(7, 10))
BUDGETS = (Q(0), Q(1, 10**13), Q(1, 10**11), Q(1, 10**8))
PRECISION = (32, 40, 48, 56)


def integral_square(edge_fraction, odd):
    """Exact integral from 0 to edge_fraction of the squared profile."""
    coefficients = [Q(256 * (-1)**j * comb(4, j)) for j in range(5)]
    if odd:
        result = [Q(0)] * 7
        for j, coefficient in enumerate(coefficients):
            for k, factor in enumerate((1, -4, 4)):
                result[j + k] += coefficient * factor
        coefficients = result
    return sum(coefficient * edge_fraction ** (j + 5) / (j + 5)
               for j, coefficient in enumerate(coefficients))


def allowances(width):
    if width < LOG_LO:
        return [("uniform", Q(0)), ("edge", Q(0)), ("joint", Q(0))]
    assert LOG_HI < width < Q(109, 100) and width < 2 * LOG_LO
    edge_width = width - LOG_LO
    edge_fraction = edge_width / width
    # On each edge only one translated profile contributes.
    square_peak = LOG_HI**2 / 2 * (16 * edge_fraction**2)**2
    # Each column has the same uniform peak bound. The edge variant retains
    # the shorter measure. The joint Gram is diagonal by reflection parity.
    uniform = 2 * width * square_peak
    edge = 4 * edge_width * square_peak
    joint = width * LOG_HI**2 * max(integral_square(edge_fraction, odd)
                                    for odd in (False, True))
    assert 0 < joint < edge < uniform
    return [("uniform", uniform), ("edge", edge), ("joint", joint)]


def rounded_up(bound, bits):
    scaled = bound * 2**bits
    numerator = -(-scaled.numerator // scaled.denominator)
    return Q(numerator, 2**bits)


def select(candidates, budget):
    """Select the first eligible allowance in the declared finite menu."""
    attempts = 0
    for name, bound in candidates:
        for bits in PRECISION:
            attempts += 1
            upper = rounded_up(bound, bits)
            if upper <= budget:
                assert bound <= upper
                return name, bits, attempts, upper
    return "unknown", "", attempts, ""


def main():
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(("width", "prime_return", "uniform_upper", "edge_upper",
                     "joint_upper", "budget", "selected", "bits", "attempts",
                     "dyadic_allowance"))
    for width in WIDTHS:
        candidates = allowances(width)
        for budget in BUDGETS:
            verdict = select(candidates, budget)
            writer.writerow((width, 0 if width < LOG_LO else 1,
                             *(f"{float(bound):.8e}" for _, bound in candidates),
                             budget, *verdict))


if __name__ == "__main__":
    main()
