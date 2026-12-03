from __future__ import annotations

import unittest

from pgi.engine import unfold
from pgi.math import coulombpt
from pgi.math.continuum import _q
from pgi.math.induct import uniform_theorem
from pgi.math.kernel import NotExact
from pgi.model import Request


def run(ask: str) -> str:
    return unfold(Request(ask=ask, seed=1), use_store=False).claims[0].atom


class CoulombPointTests(unittest.TestCase):
    def test_theorems_check_and_keep_their_premise(self) -> None:
        for name in coulombpt.THEOREMS:
            theorem = uniform_theorem(name)
            self.assertTrue(theorem.checks, name)
            self.assertIn("C^2 regularity", theorem.premise)
            self.assertIn("sigma_ess in [0, oo) and absolute continuity are cited", theorem.premise)
            self.assertTrue(run(f"what is uniform({name})").startswith("forall("), name)

    def test_energy_radius(self) -> None:
        self.assertEqual(coulombpt.energy_radius(_q(1), 0), 1)
        self.assertEqual(coulombpt.energy_radius(_q(1, 2), 1), 16)
        self.assertEqual(coulombpt.energy_radius(_q(3), 4), 20)
        with self.assertRaises(NotExact):
            coulombpt.energy_radius(_q(0), 1)
        with self.assertRaises(NotExact):
            coulombpt.energy_radius(_q(1), -1)

    def test_nonzero_conditions_are_stated(self) -> None:
        shown = "\n".join(coulombpt.coulomb_no_positive().checks)
        for cond in ("given r != 0", "given k, r != 0", "given p != 0", "given c != 0"):
            self.assertIn(cond, shown)

    def test_no_closedness_is_used(self) -> None:
        shown = "\n".join(coulombpt.coulomb_ess_lower().checks)
        self.assertIn("no appeal to closedness", shown)


if __name__ == "__main__":
    unittest.main()
