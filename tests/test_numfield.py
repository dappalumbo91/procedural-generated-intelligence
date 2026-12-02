"""Exact arithmetic in a simple totally real cubic field."""

from __future__ import annotations

import unittest

from pgi.math.algebraic import show_poly
from pgi.math.numfield import (
    const_coords,
    field_add,
    field_inner,
    field_inv,
    field_mul,
    field_nullspace,
    field_sub,
    field_sqrt,
    field_trace,
    generator_coords,
    one_coords,
    require_minpoly,
    splits_completely,
)
from pgi.math.rational import Ratio


class NumberFieldTests(unittest.TestCase):
    def test_cubic_field_sqrt_trace_and_nullspace(self) -> None:
        minpoly = require_minpoly((1, -2, -1, 1))
        self.assertEqual(show_poly(minpoly), "x^3 - x^2 - 2 * x + 1")
        self.assertTrue(splits_completely(minpoly))
        self.assertEqual(field_trace(one_coords(minpoly), minpoly), Ratio(3, 1))
        self.assertEqual(field_trace(generator_coords(minpoly), minpoly), Ratio(1, 1))
        generator = generator_coords(minpoly)
        # 2 - 5α + 4α² is a square, (1 - α + α²)².
        radicand = (
            Ratio(2, 1),
            Ratio(-5, 1),
            Ratio(4, 1),
        )
        root = field_sqrt(radicand, minpoly)
        self.assertEqual(field_mul(root, root, minpoly), radicand)
        self.assertEqual(field_mul(root, field_inv(root, minpoly), minpoly), one_coords(minpoly))
        hermitian = (
            (Ratio(0, 1), Ratio(1, 1), Ratio(0, 1)),
            (Ratio(1, 1), Ratio(0, 1), Ratio(1, 1)),
            (Ratio(0, 1), Ratio(1, 1), Ratio(1, 1)),
        )
        shifted = []
        for i in range(3):
            row = []
            for j in range(3):
                entry = const_coords(hermitian[i][j], minpoly)
                if i == j:
                    entry = field_sub(entry, generator, minpoly)
                row.append(entry)
            shifted.append(row)
        space = field_nullspace(shifted, minpoly)
        self.assertEqual(len(space), 1)
        # Reconstruction: Tr(α u_i u_j) = H_ij once u is a unit eigenvector.
        scale = field_sqrt(field_inner(space[0], space[0], minpoly), minpoly)
        unit = tuple(field_mul(component, field_inv(scale, minpoly), minpoly) for component in space[0])
        self.assertEqual(field_inner(unit, unit, minpoly), one_coords(minpoly))
        for i in range(3):
            for j in range(3):
                entry = field_trace(field_mul(generator, field_mul(unit[i], unit[j], minpoly), minpoly), minpoly)
                self.assertEqual(entry, hermitian[i][j])


if __name__ == "__main__":
    unittest.main()
