from __future__ import annotations

import unittest

from pgi.engine import unfold
from pgi.math import hydrogen
from pgi.math.induct import uniform_theorem
from pgi.model import Request


def run(ask: str) -> str:
    return unfold(Request(ask=ask, seed=1), use_store=False).claims[0].atom


class HydrogenTests(unittest.TestCase):
    def test_theorems_check(self) -> None:
        for name in hydrogen.THEOREMS:
            theorem = uniform_theorem(name)
            self.assertTrue(theorem.checks, name)
            self.assertTrue(run(f"what is uniform({name})").startswith("forall("), name)

    def test_scope(self) -> None:
        for name in ("hardy", "kato_rellich", "partial_waves", "radial_regularity"):
            self.assertIsNone(uniform_theorem(name).premise, name)
        self.assertIn("absolute continuity on (0, oo) is cited", hydrogen.ess_upper().premise)
        self.assertIn("Kummer", hydrogen.ess_upper().premise)
        for name in ("coulomb_no_positive", "coulomb_weyl"):
            self.assertIn("absolute continuity on (0, oo)", uniform_theorem(name).premise)
            self.assertIn("pgi.math.hydrogen", uniform_theorem(name).premise)


if __name__ == "__main__":
    unittest.main()
