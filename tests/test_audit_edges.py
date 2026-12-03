"""Edge inputs found by the audit: each one used to crash or be accepted by a malformed check."""

from __future__ import annotations

import unittest

from pgi.engine import unfold
from pgi.math.kernel import KernelError, Theorem
from pgi.math.rational import eval_rat
from pgi.math.real import eval_real
from pgi.math.syntax import App, Eq, IntLit
from pgi.model import Request


def run(ask: str) -> str:
    return unfold(Request(ask=ask, seed=1), use_store=False).claims[0].atom


class AuditEdgeTests(unittest.TestCase):
    def test_neg_rule_needs_exactly_one_argument(self) -> None:
        with self.assertRaises(KernelError):
            Theorem(Eq(App("neg", (IntLit(3), IntLit(4))), IntLit(-3)), "Int.neg")
        self.assertEqual(Theorem(Eq(App("neg", (IntLit(3),)), IntLit(-3)), "Int.neg").rule, "Int.neg")

    def test_evaluators_refuse_the_wrong_arity(self) -> None:
        for bad in (App("add", (IntLit(1), IntLit(2), IntLit(3))), App("add", (IntLit(1),)), App("neg", (IntLit(1), IntLit(5)))):
            with self.assertRaises(KernelError):
                eval_rat(bad)
            with self.assertRaises(KernelError):
                eval_real(bad)

    def test_real_layer_takes_closed_integer_powers(self) -> None:
        self.assertEqual(run("prove sqrt(2)^2 = 2"), "identity(sqrt(2)^2 = 2)")
        self.assertTrue(run("prove sqrt(2)^2 = 3").startswith("open("))
        self.assertEqual(run("prove sqrt(2)^-2 = 1/2"), "identity(sqrt(2)^-2 = 1 / 2)")
        self.assertEqual(run("what is sqrt(0)^0"), "open(0^0 stays open)")
        self.assertEqual(run("what is sqrt(0)^-1"), "open(division by zero)")
        self.assertEqual(run("what is sqrt(2)^(1/2)"), "open(this exponent is not a closed integer)")
        self.assertEqual(run("what is sqrt(2)^33"), "open(this power exceeds the exponent limit)")

    def test_a_transcendental_term_equals_itself(self) -> None:
        self.assertEqual(run("prove pi = pi"), "identity(pi = pi)")
        self.assertEqual(run("prove exp(1) = exp(1)"), "identity(exp(1) = exp(1))")
        self.assertTrue(run("prove log(0) = log(0)").startswith("open("))
        self.assertTrue(run("prove pi = 22/7").startswith("open("))

    def test_named_coulomb_laws_admit_only_their_own_right_side(self) -> None:
        self.assertEqual(run("prove gammacabs2(eta) = pi * eta / sinh(pi * eta)"), "identity(gammacabs2(eta) = pi * eta / sinh(pi * eta), given eta ≠ 0)")
        for false in (
            "prove gammacabs2(eta) = pi",
            "prove gammacabs2(eta) = 3 * pi * eta / (exp(pi * eta) - exp((-pi) * eta))",
            "prove gammacabs2(x) = pi * eta / sinh(pi * eta)",
            "prove rutherfordabs2(eta, k, theta) = 5",
            "prove rutherfordabs2(eta, k, theta) = eta^2 / (2 * k^2 * sin(theta / 2)^4)",
            "prove 0 = coulombresidual(4)",
        ):
            self.assertTrue(run(false).startswith("open("), false)

    def test_exponential_enclosure_contains_the_value(self) -> None:
        # exp(-1/2) = 0.606530659712633423603799534991...; the old tail bound put the lower end above it.
        self.assertTrue(run("prove 60653065971263342360379970/100000000000000000000000000 <= exp(-1/2)").startswith("open("))
        self.assertTrue(run("prove 60653065971263342360379950/100000000000000000000000000 <= exp(-1/2)").startswith("identity("))
        # exp(37/3) = 227142.6091466567362785990...; the old upper end fell below it.
        self.assertTrue(run("prove exp(37/3) <= 2271426091466567/10000000000").startswith("open("))
        self.assertTrue(run("prove exp(37/3) <= 2271426091466568/10000000000").startswith("identity("))

    def test_trig_of_pi_plus_a_rational_is_not_trig_of_pi(self) -> None:
        # q * pi + r with r != 0 used to be read as q * pi, so cos(pi + 1) was proved equal to -1.
        for false in ("prove cos(pi + 1) = -1", "prove sin(pi + 4) = 0", "prove cos(pi + 4) = -1"):
            self.assertTrue(run(false).startswith("open("), false)
        self.assertEqual(run("prove cos(pi) = -1"), "identity(cos(pi) = -1)")
        self.assertEqual(run("prove sin(pi/6) = 1/2"), "identity(sin(pi / 6) = 1 / 2)")

    def test_division_by_a_negative_enclosure(self) -> None:
        # 2/(pi - 4) = -2.3298961831...; the reciprocal of a negative enclosure used to come out crossed.
        self.assertEqual(run("prove 2/(pi - 4) <= -2"), "identity(2 / (pi - 4) <= -2)")
        self.assertEqual(run("prove -3 <= 2/(pi - 4)"), "identity(-3 <= 2 / (pi - 4))")
        self.assertTrue(run("prove 2/(pi - 4) <= -3").startswith("open("))

    def test_a_refused_kernel_step_stays_open(self) -> None:
        for ask in ("prove clifford() = pi", "prove commutator(pauli(x), pauli(y)) = pi"):
            self.assertTrue(run(ask).startswith("open(the kernel refused this input"), ask)
        self.assertTrue(run("prove anticommutator(gamma(0), gamma(0)) = 2").startswith("open("))
        self.assertEqual(run("what is commutator(pauli(x), pauli(y))"), "cmatrix([[2 * i, 0], [0, -2 * i]])")

    def test_free_energy_belongs_to_planewave_k_only(self) -> None:
        # freeenergy used to return k^2 / 2 for any plane-wave argument.
        self.assertEqual(run("prove freeenergy(planewave(k)) = k^2 / 2"), "identity(freeenergy(planewave(k)) = k^2 / 2)")
        for ask in ("prove freeenergy(planewave(k + 1/7)) = k^2 / 2", "prove freeenergy(planewave(2*k)) = k^2 / 2", "what is freeenergy(planewave(3))"):
            self.assertTrue(run(ask).startswith("open("), ask)


    def test_deep_input_does_not_crash(self) -> None:
        self.assertEqual(
            run("what is " + "(" * 500 + "1" + ")" * 500),
            "open(this expression nests too deeply to check, so it stays open)",
        )
        self.assertEqual(
            run("what is " + "+".join(["1"] * 900)),
            "open(this expression nests too deeply to check, so it stays open)",
        )


if __name__ == "__main__":
    unittest.main()
