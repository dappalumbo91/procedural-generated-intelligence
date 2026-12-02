"""The oscillator on the Hermite span: finite-rank spectral checks, not the unbounded theorem."""

from __future__ import annotations

import unittest

from pgi.engine import unfold
from pgi.math.continuum import _poly_const, _q, bessel_gap, bessel_gap_is_positive, gausswave
from pgi.model import Request


def run(ask: str) -> str:
    return unfold(Request(ask=ask, seed=1), use_store=False).claims[0].atom


class OscillatorSpanTests(unittest.TestCase):
    def test_hermite_gaussians_are_oscillator_eigenfunctions(self) -> None:
        for n, energy in ((0, "1/2"), (3, "7/2"), (8, "17/2")):
            ask = f"prove hoham(hermite({n})) = {energy} * hermite({n})"
            shown = energy.replace("/", " / ")
            self.assertEqual(run(ask), f"identity(hoham(hermite({n})) = {shown} * hermite({n}))")
        self.assertEqual(
            run("prove hoham(hermite(3)) = 3 * hermite(3)"),
            "open(hoham(hermite(3)) = 3 * hermite(3) is not a theorem)",
        )
        self.assertEqual(
            run("what is hoham(gausswave(x^2, 1))"),
            "-1/2 * (2 - 5 * x^2) * exp(-x^2 / 2)",
        )

    def test_finite_rank_projection_and_spectral_action(self) -> None:
        f = "gausswave(x^4 + x, 1)"
        self.assertEqual(run(f"prove hoproject(4, {f}) = {f}"), f"identity(hoproject(4, {f}) = {f})")
        self.assertEqual(
            run(f"prove hoproject(3, {f}) = {f}"),
            f"open(hoproject(3, {f}) = {f} is not a theorem)",
        )
        self.assertEqual(
            run(f"prove hoham({f}) = hospectral(4, {f})"),
            f"identity(hoham({f}) = hospectral(4, {f}))",
        )
        self.assertEqual(run(f"prove besselgap(4, {f}) = 0"), f"identity(besselgap(4, {f}) = 0)")

    def test_resolvent_off_the_spectrum(self) -> None:
        f = "gausswave(x^4 + x, 1)"
        ok = f"hoham(horesolvent(1, 4, {f})) - horesolvent(1, 4, {f}) = {f}"
        self.assertEqual(run(f"prove {ok}"), f"identity({ok})")
        short = f"hoham(horesolvent(1, 3, {f})) - horesolvent(1, 3, {f}) = {f}"
        self.assertEqual(run(f"prove {short}"), f"open({short} is not a theorem)")
        self.assertEqual(
            run("what is horesolvent(1/2, 2, hermite(0))"),
            "open(this resolvent point is an eigenvalue of the oscillator)",
        )

    def test_bessel_gap_is_exact_at_each_cutoff_and_not_a_limit(self) -> None:
        self.assertEqual(
            run("what is besselgap(0, gausswave(1, 2))"),
            "(-2/3 + 1/2 * sqrt(2)) * sqrt(pi)",
        )
        self.assertEqual(
            run("what is besselgap(8, gausswave(1, 2))"),
            "(-890747/1259712 + 1/2 * sqrt(2)) * sqrt(pi)",
        )
        wide = gausswave(_poly_const(1), _q(2))
        for n in (0, 2, 4, 6, 8):
            self.assertTrue(bessel_gap_is_positive(n, wide))
        # The tail x^9 e^{-x^2/2} leaves exactly |<psi_9, f>|^2 = 9!/2^9 sqrt(pi) above N = 8.
        self.assertEqual(run("what is besselgap(8, gausswave(x^9, 1))"), "2835/4 * sqrt(pi)")

    def test_outside_the_span_stays_open(self) -> None:
        self.assertEqual(
            run("what is hoproject(9, hermite(0))"),
            "open(this Hermite index stays outside the admitted range)",
        )
        self.assertEqual(
            run("what is hoham(expwave(1))"),
            "open(the oscillator Hamiltonian is admitted on the Gaussian class)",
        )


if __name__ == "__main__":
    unittest.main()
