from __future__ import annotations

import unittest

from pgi.engine import unfold
from pgi.math import l2space, riemann
from pgi.math.continuum import _q
from pgi.math.expreal import _qle
from pgi.math.induct import uniform_theorem
from pgi.math.kernel import KernelError, NotExact
from pgi.model import Request


def run(ask: str) -> str:
    return unfold(Request(ask=ask, seed=1), use_store=False).claims[0].atom


class RiemannTests(unittest.TestCase):
    def test_theorems_check_without_premises(self) -> None:
        for name in (*riemann.THEOREMS, *l2space.THEOREMS):
            theorem = uniform_theorem(name)
            self.assertTrue(theorem.checks, name)
            self.assertIsNone(theorem.premise, name)
            self.assertTrue(run(f"what is uniform({name})").startswith("forall("), name)

    def test_midpoint_sums_are_exact_for_squares(self) -> None:
        f = riemann.poly_point((_q(0), _q(0), _q(1)))
        for j in (1, 2, 5):
            lo, hi = riemann.midpoint_sum(f, _q(0), _q(1), j)
            self.assertEqual(lo, hi)
            self.assertEqual(lo, _q(4 * j * j - 1, 12 * j * j))

    def test_enclosure_contains_the_exact_polynomial_integral(self) -> None:
        coeffs = (_q(1), _q(-2), _q(0), _q(3))
        exact = riemann.poly_integral(coeffs, _q(-1), _q(2))
        lo, hi = riemann.riemann_enclose(riemann.poly_point(coeffs), riemann.poly_lipschitz(coeffs, _q(2)), _q(-1), _q(2), 16)
        self.assertTrue(_qle(lo, exact) and _qle(exact, hi))
        # with no error term the bare midpoint sum misses the exact value: the modulus is doing real work
        lo2, hi2 = riemann.riemann_enclose(riemann.poly_point(coeffs), _q(0), _q(-1), _q(2), 2)
        self.assertFalse(_qle(lo2, exact) and _qle(exact, hi2))

    def test_gaussian_enclosure_meets_the_series(self) -> None:
        from pgi.math.measure import interval_enclose

        lo, hi = riemann.riemann_enclose(riemann.gauss_point(_q(1), 0), riemann.gauss_lipschitz(_q(1), 0, _q(1)), _q(0), _q(1), 40)
        slo, shi = interval_enclose(_q(0), _q(1), _q(1), 0, 30)
        self.assertTrue(_qle(lo, shi) and _qle(slo, hi))
        self.assertTrue(_qle(lo, _q(8556243, 10000000)) and _qle(_q(8556244, 10000000), hi))

    def test_refusals(self) -> None:
        f = riemann.poly_point((_q(1),))
        with self.assertRaises(NotExact):
            riemann.midpoint_sum(f, _q(1), _q(1), 3)
        with self.assertRaises(NotExact):
            riemann.midpoint_sum(f, _q(0), _q(1), 0)
        with self.assertRaises(NotExact):
            riemann.riemann_enclose(f, _q(-1), _q(0), _q(1), 2)

    def test_nonzero_conditions_are_stated(self) -> None:
        shown = "\n".join(riemann.riemann_modulus().checks + riemann.rational_class().checks + l2space.diagonal_spectral().checks)
        for cond in ("given q != 0", "given J != 0", "given K != 0", "given 1 + x^2, 1 + y^2 != 0", "given y != 0", "given d != 0"):
            self.assertIn(cond, shown)

    def test_cited_base_is_gone_from_the_density_chain(self) -> None:
        for name in ("gauss_integral", "series_exchange", "gauss_fourier", "ftc_mixed", "step_density", "oscillator_esa_step"):
            self.assertIsNone(uniform_theorem(name).premise, name)
        shown = "\n".join(uniform_theorem("oscillator_esa").checks)
        self.assertIn("diagonal_spectral", shown)
        self.assertNotIn("Reed-Simon VIII.3:", shown)
        # the abstract-L2 statement keeps its density premise; the L2_step one does not need it
        self.assertIn("given the density of D in L2", run("what is uniform(oscillator_esa)"))

    def test_spectral_statement(self) -> None:
        self.assertEqual(
            run("what is uniform(oscillator_spectral)"),
            "forall(the spectral theorem for H = (P^2 + X^2)/2 in L2_step: H on D is essentially self-adjoint, H = sum (n + 1/2) P_n, sum P_n = 1,"
            " sigma(H) = {n + 1/2 : n >= 0})",
        )

    def test_a_false_identity_is_refused(self) -> None:
        from pgi.math.induct import K, V, _poly_zero, mul, sub

        q = V("q")
        with self.assertRaises(KernelError):
            _poly_zero(sub(mul(q, q), mul(K(2), q)), "q^2 = 2q is not an identity")


if __name__ == "__main__":
    unittest.main()
