"""exp(q) as a checked Cauchy real, and coherent states in the closure of the Hermite span."""

from __future__ import annotations

import unittest

from pgi.engine import unfold
from pgi.math import expreal
from pgi.math.continuum import _q
from pgi.math.induct import uniform_theorem
from pgi.model import Request


def run(ask: str) -> str:
    return unfold(Request(ask=ask, seed=1), use_store=False).claims[0].atom


class CheckedExponentialTests(unittest.TestCase):
    def test_every_series_theorem_checks(self) -> None:
        for name in expreal.THEOREMS:
            theorem = uniform_theorem(name)
            self.assertTrue(theorem.checks, name)
            self.assertIsNone(theorem.premise, name)

    def test_enclosures_and_modulus(self) -> None:
        self.assertEqual(run("what is expenclose(1, 12)"), "interval(16926797483/6227020800, 5642265829/2075673600)")
        self.assertEqual(run("what is expenclose(-2, 12)"), "interval(6081075/44933411, 823007/6081075)")
        self.assertEqual(run("what is expenclose(0, 0)"), "interval(1, 1)")
        self.assertEqual(run("what is expmodulus(1, 1/1000000000000)"), "15")

    def test_product_law_bound_holds_far_out(self) -> None:
        a, b = _q(5, 3), _q(-7, 4)
        c = _q(41, 12)
        for n in range(expreal.exp_start(c), expreal.exp_start(c) + 30, 5):
            diff = expreal._qabs(expreal._qsub(expreal._qmul(expreal.exp_partial(a, n), expreal.exp_partial(b, n)), expreal.exp_partial(expreal._qadd(a, b), n)))
            self.assertTrue(expreal._qle(diff, expreal.exp_add_bound(a, b, n)))

    def test_positivity_and_nested_enclosures(self) -> None:
        for q in (_q(-1), _q(-9, 2)):
            low = expreal.exp_lower(q)
            self.assertGreater(low.num, 0)
            lo1, hi1 = expreal.exp_enclose(q, expreal.exp_start(q) + 4)
            lo2, hi2 = expreal.exp_enclose(q, expreal.exp_start(q) + 20)
            self.assertTrue(expreal._qle(lo1, hi2) and expreal._qle(lo2, hi1))

    def test_before_the_start_the_modulus_stays_open(self) -> None:
        self.assertEqual(run("what is cohtail(2, 0, 1)"), "open(the exponential modulus starts at N + 2 >= 2|q|)")


class CoherentStateTests(unittest.TestCase):
    def test_coherent_tail_and_modulus(self) -> None:
        self.assertEqual(run("what is cohtail(1, 1, 4)"), "1/60 * sqrt(pi)")
        self.assertEqual(run("what is cohmodulus(2, 0, 1/1000000)"), "13")
        self.assertEqual(run("prove cohtail(0, 0, 0) = 0"), "identity(cohtail(0, 0, 0) = 0)")

    def test_closure_statement_names_its_class(self) -> None:
        self.assertEqual(
            run("what is uniform(hermite_closure)"),
            "forall(the closure of the Hermite span contains every poly(x) e^{-x^2/2}, every e^{-beta x^2/2} (beta > 0 rational)"
            " and every coherent state e^{-(x-a)^2/2 + i k x} (a, k rational))",
        )
        # density in all of L2 is not claimed: the self-adjointness statement keeps its premise
        self.assertIn("given the density of D in L2", run("what is uniform(oscillator_esa)"))


if __name__ == "__main__":
    unittest.main()
