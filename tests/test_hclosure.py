"""Polynomial times wider Gaussians, and shifted Gaussians, in the closure of the Hermite span."""

from __future__ import annotations

import unittest

from pgi.engine import unfold
from pgi.math import hclosure
from pgi.math.continuum import _q
from pgi.math.induct import _le, uniform_theorem
from pgi.model import Request


def run(ask: str) -> str:
    return unfold(Request(ask=ask, seed=1), use_store=False).claims[0].atom


class WidthSeriesTests(unittest.TestCase):
    def test_theorems_check(self) -> None:
        for name in hclosure.THEOREMS:
            self.assertTrue(uniform_theorem(name).checks, name)

    def test_exact_distance_under_the_bound(self) -> None:
        for beta, k, m in ((_q(3, 2), 0, 3), (_q(1, 2), 2, 4), (_q(9, 5), 1, 6), (_q(1, 3), 3, 5)):
            exact = hclosure.width_distance(beta, k, m)
            self.assertTrue(_le(exact, hclosure.width_tail(beta, k, m)), (beta, k, m))

    def test_width_tail_values(self) -> None:
        self.assertEqual(run("what is widthtail(3/2, 0, 3)"), "6435/2097152 * sqrt(pi)")
        self.assertEqual(run("what is widthtail(1, 4, 0)"), "0")
        self.assertEqual(run("what is widthtail(2, 0, 3)"), "open(the width series is checked for 0 < beta < 2)")

    def test_wide_widths_have_membership_without_a_composed_modulus(self) -> None:
        statement = run("what is uniform(gaussian_closure)")
        self.assertIn("checked moduli for 0 < beta < 2", statement)


class ShiftSeriesTests(unittest.TestCase):
    def test_shift_tail_and_modulus(self) -> None:
        self.assertEqual(run("what is shifttail(1, 1, 4)"), "1/60 * sqrt(pi)")
        self.assertEqual(run("prove shifttail(3/2, 0, 0) = 0"), "identity(shifttail(3 / 2, 0, 0) = 0)")
        self.assertEqual(run("what is shiftmodulus(1, 1, 1/1000)"), "pair(7, 0)")
        self.assertEqual(run("what is shiftmodulus(1/2, 2, 1/100)"), "pair(9, 10)")


if __name__ == "__main__":
    unittest.main()
