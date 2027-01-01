#!/usr/bin/env python3
"""Floating-point diagnostic for the full defect on the two trial columns.

Uses NumPy and Gauss-Legendre quadrature. The output is a search diagnostic,
with no interval guarantee or claim about the full moment space.
"""
import csv
import math
import sys

import numpy as np
from numpy.polynomial.legendre import leggauss, legvander


def trial(width, order):
    nodes, weights = leggauss(order)
    log_two = math.log(2)

    def profile(t):
        s = np.clip(np.asarray(t) / width, 0, 1)
        even = 16 * (s * (1 - s))**2
        return np.stack((even, (2 * s - 1) * even), axis=-1)

    def grid(left, right):
        return left + (right - left) * (nodes + 1) / 2, weights * (right - left) / 2

    breaks = sorted({0, width / 2, width, *(
        (width - log_two, log_two) if log_two < width else ())})
    pieces = [grid(left, right) for left, right in zip(breaks, breaks[1:])]
    t, wt = (np.concatenate(parts) for parts in zip(*pieces))
    f = profile(t)
    forward = (wt * np.exp(t / 2)) @ f
    backward = (wt * np.exp(-t / 2)) @ f
    ruling = np.exp(t[:, None] / 2) * backward + np.exp(-t[:, None] / 2) * forward
    arch = (math.log(4 * math.pi) + np.euler_gamma + math.log(math.tanh(width / 2))) * f
    for i, y in enumerate(t):
        # Split at the two points where one displaced profile exits.
        edges = sorted({0, y, width - y, width})
        for left, right in zip(edges, edges[1:]):
            x, wx = grid(left, right)
            numerator = (profile(y - x) + profile(y + x)
                         - 2 * np.exp(-x[:, None] / 2) * f[i])
            arch[i] += (wx * np.exp(x / 2) / (2 * np.sinh(x))) @ numerator
    prime = (log_two / math.sqrt(2)) * (profile(t - log_two) + profile(t + log_two))
    response = ruling - arch - prime
    matrix = f.T @ (wt[:, None] * response)
    matrix = (matrix + matrix.T) / 2

    for degree in (0, 2, 4, 8):
        probes = legvander(2 * t / width - 1, degree)
        coefficients = ((2 * np.arange(degree + 1) + 1) / width)[:, None] * (
            probes.T @ (wt[:, None] * response))
        remainder = response - probes @ coefficients
        joint = remainder.T @ (wt[:, None] * remainder)
        # Sampled supremum only. The exact first-return benchmark is separate.
        uniform = width * np.sum(np.max(abs(remainder), axis=0)**2)
        margin = np.linalg.eigvalsh(matrix - joint)[0]
        yield (width, order, degree, uniform, np.linalg.eigvalsh(joint)[-1], margin)


def main():
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(("width", "quadrature_order", "probe_degree", "sampled_uniform",
                     "joint_eigenvalue", "trial_lower_eigenvalue"))
    for width in (0.69, 0.693, 0.694, 0.70):
        for order in (24, 48):
            for row in trial(width, order):
                writer.writerow((*row[:3], *(f"{value:.9g}" for value in row[3:])))


if __name__ == "__main__":
    main()
