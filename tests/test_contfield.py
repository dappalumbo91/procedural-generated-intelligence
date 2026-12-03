"""Coulomb's continuous spectrum by checked Weyl sequences, continuum waves, and phi(x) as a distribution."""

from __future__ import annotations

import unittest

from pgi.engine import unfold
from pgi.math import coulombcont, fielddist
from pgi.math.continuum import _q
from pgi.math.expreal import _qle, _qmul
from pgi.math.induct import uniform_theorem
from pgi.math.kernel import NotExact
from pgi.model import Request


def run(ask: str) -> str:
    return unfold(Request(ask=ask, seed=1), use_store=False).claims[0].atom


class CoulombContinuumTests(unittest.TestCase):
    def test_theorems_check(self) -> None:
        for name in (*coulombcont.THEOREMS, *fielddist.THEOREMS):
            self.assertTrue(uniform_theorem(name).checks, name)
        self.assertIn("given the cited self-adjointness of H", run("what is uniform(coulomb_weyl)"))
        self.assertIn("sigma_ess = [0, oo)", coulombcont.coulomb_weyl().premise)

    def test_weyl_radius_meets_the_tolerance(self) -> None:
        for k, ell, eps in ((_q(1), 0, _q(1, 10)), (_q(5), 3, _q(1, 20))):
            r = coulombcont.weyl_radius(k, ell, eps)
            q = _q(eps.num, 4 * eps.den)
            t1, t2, t3, t4 = coulombcont.weyl_terms(k, ell, r)
            self.assertTrue(_qle(t1, _qmul(q, q)) and _qle(t2, _qmul(q, q)) and _qle(t3, q) and _qle(t4, q))
        with self.assertRaises(NotExact):
            coulombcont.weyl_radius(_q(1), 0, _q(0))
        with self.assertRaises(NotExact):
            coulombcont.weyl_terms(_q(1), 0, 1)

    def test_wave_coefficients(self) -> None:
        a = coulombcont.wave_coefficients(_q(1), 0, 3)
        # eta = -1: a_1 = 2 eta/2 = -1, a_2 = (2 eta a_1 - a_0)/6 = 1/6
        self.assertEqual(a[:3], [_q(1), _q(-1), _q(1, 6)])
        with self.assertRaises(NotExact):
            coulombcont.wave_coefficients(_q(0), 0, 3)


class FieldDistributionTests(unittest.TestCase):
    def test_bound_and_divergence(self) -> None:
        step = ((_q(0), _q(1), _q(2)),)
        self.assertEqual(fielddist.field_bound(step, 0, _q(1), _q(1)), _q(4))
        with self.assertRaises(NotExact):
            fielddist.field_bound(step, 0, _q(1), _q(0))
        with self.assertRaises(NotExact):
            fielddist.field_bound(((_q(5), _q(7), _q(1)),), 0, _q(1), _q(1))
        small, big = fielddist.point_norm_lower(_q(1), 10), fielddist.point_norm_lower(_q(1), 100)
        self.assertTrue(_qle(small, big) and small != big)
        self.assertIn("infinite-volume limit", fielddist.field_distribution().premise)


if __name__ == "__main__":
    unittest.main()
