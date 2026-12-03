from __future__ import annotations

import unittest

from pgi.engine import unfold
from pgi.math import freefield
from pgi.math.induct import uniform_theorem
from pgi.model import Request


def run(ask: str) -> str:
    return unfold(Request(ask=ask, seed=1), use_store=False).claims[0].atom


class FreeFieldInfiniteTests(unittest.TestCase):
    def test_theorem_checks_without_premise(self) -> None:
        theorem = uniform_theorem("free_field_infinite")
        self.assertTrue(theorem.checks)
        self.assertIsNone(theorem.premise)
        self.assertIn("spectrum {0} U [m, oo)", run("what is uniform(free_field_infinite)"))

    def test_conditions_and_scope_are_stated(self) -> None:
        shown = "\n".join(freefield.free_field_infinite().checks)
        self.assertIn("given S = omega^{1/2} != 0", shown)
        self.assertIn("exactly", shown)
        self.assertIn("Not built: interacting fields, and higher space dimensions", freefield.__doc__)


if __name__ == "__main__":
    unittest.main()
