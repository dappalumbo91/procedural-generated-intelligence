"""Refusals that a source-mutation run showed no test was pinning down."""

from __future__ import annotations

import unittest

from pgi.engine import unfold
from pgi.math.kernel import KernelError, NotExact, anchor, numeral_div, numeral_pow
from pgi.math.rational import rat_normalize
from pgi.model import Request


def run(ask: str) -> str:
    return unfold(Request(ask=ask, seed=1), use_store=False).claims[0].atom


class RefusalTests(unittest.TestCase):
    def test_an_observable_needs_a_source(self) -> None:
        with self.assertRaises(KernelError):
            anchor("x", 3, "  ")

    def test_integer_and_rational_limits_and_zero_divisors(self) -> None:
        with self.assertRaises(NotExact):
            numeral_pow(2, 33)
        with self.assertRaises(NotExact):
            numeral_div(1, 0)
        with self.assertRaises(NotExact):
            rat_normalize(1, 0)
        self.assertEqual(run("what is 2^32"), "value(4294967296)")
        self.assertEqual(run("what is 2^33"), "open(this power exceeds the exponent limit)")
        self.assertEqual(run("what is (1/2)^-33"), "open(this power exceeds the exponent limit)")
        self.assertEqual(run("what is 1/0"), "open(1 / 0 is division by zero)")
        self.assertEqual(run("what is (1/2)/0"), "open(division by zero)")

    def test_transcendental_domain_edges_stay_open(self) -> None:
        for ask in ("what is log(0)", "what is log(-1)", "what is 1/(pi - pi)", "prove log(0) = 0"):
            self.assertTrue(run(ask).startswith("open("), ask)

    def test_transcendental_layer_guards_directly(self) -> None:
        # The engine answers these edges in an earlier layer, so the trans guards are checked here directly.
        from pgi.math import trans
        from pgi.math.rational import Ratio
        from pgi.math.syntax import parse_term

        for text in ("log(0)", "log(-1)", "log(-2/3)", "log(x - x)"):
            with self.assertRaisesRegex(NotExact, "logarithm of a non-positive number", msg=text):
                trans.eval_trans(parse_term(text))
        for value in (Ratio(0, 1), Ratio(-1, 2)):
            with self.assertRaisesRegex(NotExact, "logarithm of a non-positive number"):
                trans._log_ratio(value)
        straddle = trans.Enclosure(Ratio(-1, 2), Ratio(1, 2))
        with self.assertRaises(NotExact):
            trans._iv_div(trans.Enclosure(Ratio(1, 1), Ratio(1, 1)), straddle)
        with self.assertRaisesRegex(NotExact, "logarithm of a non-positive number"):
            trans._log_interval(straddle)


if __name__ == "__main__":
    unittest.main()
