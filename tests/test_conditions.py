"""Rational-function cancellations carry their nonzero conditions (Damian's ruling, t1059u)."""

from __future__ import annotations

import unittest

from pgi.engine import unfold
from pgi.model import Request


def run(ask: str, facts: tuple[str, ...] = ()) -> str:
    return unfold(Request(ask=ask, facts=facts, seed=1), use_store=False).claims[0].atom


class ConditionTests(unittest.TestCase):
    def test_cancellations_state_where_they_hold(self) -> None:
        self.assertEqual(run("prove x/x = 1"), "identity(x / x = 1, given x ≠ 0)")
        self.assertEqual(run("prove (x*y)/y = x"), "identity(x * y / y = x, given y ≠ 0)")
        self.assertEqual(run("prove x^0 = 1"), "identity(x^0 = 1, given x ≠ 0)")
        self.assertEqual(run("prove x^-2 * x^2 = 1"), "identity(x^-2 * x^2 = 1, given x ≠ 0)")
        self.assertEqual(run("what is x/x"), "value(1, given x ≠ 0)")
        self.assertEqual(run("what is (x^2-1)/(x-1)"), "poly(x + 1, given x - 1 ≠ 0)")
        self.assertEqual(run("prove d(x/x, x) = 0"), "identity(d(x / x, x) = 0, given x ≠ 0)")

    def test_transcendental_cancellations_state_where_they_hold(self) -> None:
        self.assertEqual(run("prove sin(x)/sin(x) = 1"), "identity(sin(x) / sin(x) = 1, given sin(x) ≠ 0)")
        self.assertEqual(run("prove log(x)/log(x) = 1"), "identity(log(x) / log(x) = 1, given x > 0, log(x) ≠ 0)")
        self.assertEqual(run("what is cos(x)/cos(x)"), "value(1, given cos(x) ≠ 0)")

    def test_the_zero_case_is_not_silently_covered(self) -> None:
        # Anchoring the divisor to 0 leaves the ask open; anchoring it elsewhere needs no condition.
        self.assertTrue(run("prove x/x = 1", ("x=0@test",)).startswith("open("))
        self.assertTrue(run("what is x^0", ("x=0@test",)).startswith("open("))
        self.assertEqual(run("prove x/x = 1", ("x=3@test",)), "identity(x / x = 1)")

    def test_no_condition_without_a_variable_divisor(self) -> None:
        self.assertEqual(run("prove x^2 - 1 = (x-1)*(x+1)"), "identity(x^2 - 1 = (x - 1) * (x + 1))")
        self.assertEqual(run("prove x/2 = x*(1/2)"), "identity(x / 2 = x * (1 / 2))")
        self.assertEqual(run("prove sin(x)^2 + cos(x)^2 = 1"), "identity(sin(x)^2 + cos(x)^2 = 1)")
        self.assertEqual(run("prove pi/pi = 1"), "identity(pi / pi = 1)")
        self.assertTrue(run("prove x/x = 2").startswith("open("))


if __name__ == "__main__":
    unittest.main()
