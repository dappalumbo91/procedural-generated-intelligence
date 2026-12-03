"""Rational step functions, Gaussian integrals over intervals, and density of the Hermite span in L2_step."""

from __future__ import annotations

import unittest

from pgi.engine import unfold
from pgi.math import measure
from pgi.math.continuum import _q
from pgi.math.induct import uniform_theorem
from pgi.model import Request


def run(ask: str) -> str:
    return unfold(Request(ask=ask, seed=1), use_store=False).claims[0].atom


class MeasureLayerTests(unittest.TestCase):
    def test_theorems_check(self) -> None:
        for name in measure.THEOREMS:
            self.assertTrue(uniform_theorem(name).checks, name)

    def test_step_inner_products_are_exact(self) -> None:
        s = ((_q(0), _q(1), _q(2)), (_q(1, 2), _q(3), _q(-1)))
        self.assertEqual(measure.step_inner(s, s), _q(9, 2))
        self.assertEqual(measure.step_norm2_refined(s), _q(9, 2))
        self.assertEqual(measure.step_inner(((_q(0), _q(1), _q(1)),), ((_q(2), _q(3), _q(1)),)), _q(0))

    def test_interval_integral_enclosure(self) -> None:
        low, high = measure.interval_enclose(_q(0), _q(1), _q(1), 0, 30)
        self.assertTrue(measure._qle(_q(8556243, 10000000), low) and measure._qle(high, _q(8556244, 10000000)))
        self.assertTrue(run("what is intgauss(0, 1, 1, 0, 30)").startswith("interval("))

    def test_indicator_modulus(self) -> None:
        self.assertEqual(run("what is indmodulus(0, 1, 1/10)"), "pair(17067, 2048)")
        self.assertEqual(run("what is indmodulus(1, 1, 1/10)"), "open(a step needs a rational interval with c < d)")

    def test_density_carries_its_cited_steps(self) -> None:
        shown = run("what is uniform(oscillator_esa_step)")
        self.assertIn("in L2_step", shown)
        self.assertNotIn("given", shown)
        self.assertNotIn("Reed-Simon VIII.3 then", "\n".join(uniform_theorem("oscillator_esa_step").checks))
        self.assertIn("given the density of D in L2", run("what is uniform(oscillator_esa)"))


if __name__ == "__main__":
    unittest.main()
