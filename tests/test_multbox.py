from __future__ import annotations

import unittest

from pgi.engine import unfold
from pgi.math import boxfourier, multop
from pgi.math.continuum import _q
from pgi.math.induct import uniform_theorem
from pgi.math.kernel import NotExact
from pgi.model import Request


def run(ask: str) -> str:
    return unfold(Request(ask=ask, seed=1), use_store=False).claims[0].atom


class MultiplicationAndBoxTests(unittest.TestCase):
    def test_theorems_check_without_premises(self) -> None:
        for name in (*multop.THEOREMS, *boxfourier.THEOREMS):
            theorem = uniform_theorem(name)
            self.assertTrue(theorem.checks, name)
            self.assertIsNone(theorem.premise, name)
            self.assertTrue(run(f"what is uniform({name})").startswith("forall("), name)

    def test_step_multiplication(self) -> None:
        s = ((_q(0), _q(2), _q(3)),)
        t = ((_q(1), _q(3), _q(2)),)
        self.assertEqual(multop.step_mul(s, t), ((_q(1), _q(2), _q(6)),))
        self.assertEqual(multop.step_sup(((_q(0), _q(1), _q(-5)), (_q(0), _q(1), _q(2)))), _q(3))
        with self.assertRaises(NotExact):
            multop.step_preimage(s, _q(2), _q(1))
        with self.assertRaises(NotExact):
            multop.step_mul(((_q(1), _q(1), _q(1)),), s)

    def test_box_premises_point_to_the_check(self) -> None:
        for name in ("free_hamiltonian", "smeared_field"):
            premise = uniform_theorem(name).premise
            self.assertIn("Fourier completeness checked in pgi.math.boxfourier", premise)
            self.assertNotIn("cited completeness", premise)
            self.assertIn("infinite-volume limit", premise)

    def test_nonzero_conditions_are_stated(self) -> None:
        shown = "\n".join(multop.mult_continuous().checks + boxfourier.fejer_kernel().checks + boxfourier.box_completeness().checks)
        for cond in ("given y != 0", "given |phi - z|^2 != 0", "given z != 0", "given e != 0"):
            self.assertIn(cond, shown)


if __name__ == "__main__":
    unittest.main()
