"""The Gaussian integral with the kernel's pi, the checked series exchanges, and the mixed-difference bound."""

from __future__ import annotations

import unittest

from pgi.engine import unfold
from pgi.math import exchange
from pgi.math.continuum import _q
from pgi.math.expreal import _qle
from pgi.math.induct import uniform_theorem
from pgi.math.kernel import NotExact
from pgi.model import Request


def run(ask: str) -> str:
    return unfold(Request(ask=ask, seed=1), use_store=False).claims[0].atom


class ExchangeTests(unittest.TestCase):
    def test_theorems_check_and_carry_the_compact_base(self) -> None:
        for name in exchange.THEOREMS:
            theorem = uniform_theorem(name)
            self.assertTrue(theorem.checks, name)
            self.assertEqual(theorem.premise, exchange.BASE, name)
            self.assertIn("given the cited Riemann calculus on compact intervals and boxes", run(f"what is uniform({name})"))

    def test_kernel_pi_is_four_times_the_arctangent_integral(self) -> None:
        shown = "\n".join(exchange.gauss_integral().checks)
        self.assertIn("trans._atan_inv(5) is exactly the termwise bracket", shown)
        self.assertIn("A(1) + A(1/239) = A(120/119)", shown)
        with self.assertRaises(NotExact):
            exchange._machin_step(_q(2), _q(1, 2))
        with self.assertRaises(NotExact):
            exchange.atan_series(_q(3, 2), 4)

    def test_gaussian_tails_are_upper_bounds(self) -> None:
        # int_1^oo e^{-x^2} = 0.1394...; the bound e^{-1}/2 upper-bounds it
        t0 = exchange.gauss_tail(0, _q(1), _q(1))
        self.assertTrue(_qle(_q(1394, 10000), t0))
        self.assertTrue(_qle(exchange.gauss_tail(2, _q(1), _q(3)), _q(1, 1000)))
        with self.assertRaises(NotExact):
            exchange.gauss_tail(0, _q(0), _q(1))
        with self.assertRaises(NotExact):
            exchange.exp_neg_upper(_q(-1))

    def test_exchange_certificates(self) -> None:
        r, n = exchange.exchange_certificate("shift", (_q(1),), _q(1, 10))
        self.assertTrue(_qle(exchange.exchange_bound("shift", (_q(1),), r, n), _q(1, 10)))
        with self.assertRaises(NotExact):
            exchange.exchange_bound("width2", (_q(3), _q(1), 0, 0), _q(2), 8)  # |beta - base| >= base: no envelope
        with self.assertRaises(NotExact):
            exchange.exchange_certificate("shift", (_q(1),), _q(0))
        with self.assertRaises(NotExact):
            exchange.exchange_bound("cauchy", (_q(1),), _q(1), 4)

    def test_cited_list_after_this_slice(self) -> None:
        shown = run("what is uniform(step_density)")
        for gone in ("Minkowski", "Tonelli", "Fubini", "standing value"):
            self.assertNotIn(gone, shown)
        for name in ("width_series", "shift_series"):
            self.assertNotIn("Tonelli", "\n".join(uniform_theorem(name).checks))
        self.assertIn("not Minkowski", "\n".join(uniform_theorem("riemann_shift").checks))


class SmearedFieldTests(unittest.TestCase):
    def test_smeared_field_checks_and_keeps_its_premise(self) -> None:
        from pgi.math import smeared

        theorem = uniform_theorem("smeared_field")
        self.assertTrue(theorem.checks)
        self.assertIn("infinite-volume limit are not built", theorem.premise)
        step = ((_q(0), _q(1), _q(2)),)
        self.assertEqual(smeared.smeared_tail(step, 1, 10, _q(1)), _q(2, 25))
        with self.assertRaises(NotExact):
            smeared.smeared_tail(step, 1, 0, _q(1))
        with self.assertRaises(NotExact):
            smeared.step_weight(((_q(1), _q(1), _q(1)),))

    def test_number_bounds_on_far_modes(self) -> None:
        from pgi.math import fockinf, smeared
        from pgi.math.expreal import _qadd, _qmul

        h = {10**8: _q(1, 3), -2: _q(2)}
        v = fockinf.create(-2, fockinf.create(4, fockinf.vacuum()))
        up, lo = smeared.a_dag(h, v), smeared.a_low(h, v)
        h2 = _q(37, 9)  # 1/9 + 4
        self.assertEqual(fockinf.inner(up, up), _qadd(fockinf.inner(lo, lo), _qmul(h2, fockinf.inner(v, v))))
        self.assertTrue(_qle(fockinf.inner(lo, lo), _qmul(_q(2), _qmul(h2, fockinf.inner(v, v)))))


if __name__ == "__main__":
    unittest.main()
