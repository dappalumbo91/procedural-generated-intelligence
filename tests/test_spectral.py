from __future__ import annotations

import unittest

from pgi.engine import unfold
from pgi.math import spectral
from pgi.math.induct import uniform_theorem
from pgi.model import Request


def run(ask: str) -> str:
    return unfold(Request(ask=ask, seed=1), use_store=False).claims[0].atom


class SpectralTests(unittest.TestCase):
    def test_theorems_check(self) -> None:
        for name in spectral.THEOREMS:
            theorem = uniform_theorem(name)
            self.assertTrue(theorem.checks, name)
            self.assertTrue(run(f"what is uniform({name})").startswith("forall("), name)

    def test_scope(self) -> None:
        for name in spectral.THEOREMS:
            self.assertIsNone(uniform_theorem(name).premise, name)
        shown = "\n".join(spectral.spectral_general().checks)
        self.assertIn("given 1 - c != 0", shown)
        self.assertIn("unitarily a multiplication operator", run("what is uniform(spectral_general)"))


if __name__ == "__main__":
    unittest.main()
