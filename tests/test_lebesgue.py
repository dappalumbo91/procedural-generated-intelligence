from __future__ import annotations

import unittest

from pgi.engine import unfold
from pgi.math import lebesgue
from pgi.math.induct import uniform_theorem
from pgi.model import Request


def run(ask: str) -> str:
    return unfold(Request(ask=ask, seed=1), use_store=False).claims[0].atom


class LebesgueTests(unittest.TestCase):
    def test_theorems_check(self) -> None:
        for name in lebesgue.THEOREMS:
            theorem = uniform_theorem(name)
            self.assertTrue(theorem.checks, name)
            self.assertTrue(run(f"what is uniform({name})").startswith("forall("), name)

    def test_scope(self) -> None:
        for name in lebesgue.THEOREMS:
            self.assertIsNone(uniform_theorem(name).premise, name)
        self.assertIn("isometrically isomorphic to Lebesgue L2(R)", run("what is uniform(l2step_iso)"))
        self.assertIn("pgi.math.lebesgue", "\n".join(uniform_theorem("oscillator_esa_step").checks))


if __name__ == "__main__":
    unittest.main()
