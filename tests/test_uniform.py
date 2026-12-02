"""Uniform-in-n theorems: induction with a symbolic index, not a table up to n = 8."""

from __future__ import annotations

import unittest

from pgi.engine import unfold
from pgi.math import induct
from pgi.math.continuum import _poly_const, _q, bessel_gap, gausswave, show_val
from pgi.math.kernel import KernelError
from pgi.model import Request


def run(ask: str) -> str:
    return unfold(Request(ask=ask, seed=1), use_store=False).claims[0].atom


class UniformOscillatorTests(unittest.TestCase):
    def test_every_theorem_checks(self) -> None:
        for name in induct.THEOREMS:
            theorem = induct.uniform_theorem(name)
            self.assertTrue(theorem.checks, name)
            self.assertTrue(theorem.show().startswith("forall("), name)

    def test_oscillator_for_symbolic_n(self) -> None:
        self.assertEqual(
            run("what is uniform(oscillator_eigen)"),
            "forall(n >= 0: (P^2 + X^2)/2 phi_n = (n + 1/2) phi_n, phi_n = H_n e^{-x^2/2})",
        )
        self.assertEqual(
            run("what is uniform(ladder)"),
            "forall(n >= 0: (x - d/dx) phi_n = phi_{n+1}, (x + d/dx) phi_n = 2 n phi_{n-1})",
        )
        self.assertEqual(run("what is uniform(hermite_norms)"), "forall(n >= 0: ||phi_n||^2 = 2^n n! sqrt(pi))")

    def test_a_wrong_energy_is_refused_in_the_step(self) -> None:
        n, x, h = induct.V("n"), induct.V("x"), induct.V("h")
        rules = {"x": induct.K(1), "h": induct.V("h1"), "h1": induct.V("h2")}
        second = induct._gauss_derive(induct._gauss_derive(h, rules), rules)
        ham = induct.add(induct.mpoly_smul(_q(-1, 2), second), induct.mpoly_smul(_q(1, 2), induct.mul(x, x, h)))
        ham = induct._subst(ham, "h2", induct.sub(induct.mul(induct.K(2), x, induct.V("h1")), induct.mul(induct.K(2), n, h)))
        with self.assertRaises(KernelError):
            induct._poly_zero(induct.sub(ham, induct.mul(induct.add(n, induct.K(1)), h)), "wrong energy n + 1")

    def test_self_adjointness_and_pvm_carry_the_density_premise(self) -> None:
        self.assertEqual(
            run("what is uniform(oscillator_esa)"),
            "forall(H on D is essentially self-adjoint, spectrum {n + 1/2 : n >= 0}, all pure point, given the density of D in L2)",
        )
        self.assertIn("given the density of D in L2", run("what is uniform(oscillator_pvm)"))
        self.assertEqual(run("what is uniform(completeness)"), "open(this uniform theorem is not in the kernel)")


class GaussianExpansionTests(unittest.TestCase):
    def test_central_binomial_convolution_by_certificate(self) -> None:
        self.assertEqual(
            run("what is uniform(central_convolution)"),
            "forall(k >= 0: sum_{i=0}^{k} C(2i,i) C(2k-2i,k-i) = 4^k)",
        )

    def test_checked_tail_bound_and_modulus(self) -> None:
        self.assertEqual(run("what is gausstail(2, 0)"), "1/12 * sqrt(pi)")
        self.assertEqual(run("what is gausstail(2, 8)"), "1/78732 * sqrt(pi)")
        self.assertEqual(run("what is gaussmodulus(2, 1/1000000)"), "12")
        self.assertEqual(run("prove gausstail(1, 4) = 0"), "identity(gausstail(1, 4) = 0)")
        self.assertEqual(run("what is gausstail(0, 2)"), "open(a Gaussian width must be a positive rational)")

    def test_the_bound_is_not_beaten_by_the_exact_gap(self) -> None:
        for beta in (_q(3), _q(1, 2), _q(7, 4)):
            f = gausswave(_poly_const(1), beta)
            for n in range(0, 9):
                self.assertTrue(induct._le(bessel_gap(n, f), induct.gauss_tail_bound(beta, n)), (beta, n))
        # Half the bound at N = 0 for beta = 2 is beaten: the bound is not loose by a factor of two there.
        f = gausswave(_poly_const(1), _q(2))
        half = induct.gauss_tail_bound(_q(2), 0)
        from pgi.math.continuum import _val, val_mul

        self.assertFalse(induct._le(bessel_gap(0, f), val_mul(_val(_q(1, 4)), half)))
        self.assertEqual(show_val(half), "1/12 * sqrt(pi)")


if __name__ == "__main__":
    unittest.main()
