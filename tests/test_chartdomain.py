"""Results that divide carry their nonzero conditions; at a zero divisor the case stays open (audit slice 4)."""

import unittest

from pgi.engine import unfold
from pgi.math.chartdomain import chart_conditions, geometric_conditions, simplify_conditions
from pgi.math.poly import _is_single_call
from pgi.math.syntax import parse_term
from pgi.model import Request


def run(ask: str) -> str:
    return unfold(Request(ask=ask, seed=1), use_store=False).claims[0].atom


class CoulombLawConditionTests(unittest.TestCase):
    def test_rutherford_carries_k_and_half_angle_conditions(self) -> None:
        self.assertEqual(
            run("prove rutherfordabs2(eta, k, theta) = eta^2 / (4 * k^2 * sin(theta / 2)^4)"),
            "identity(rutherfordabs2(eta, k, theta) = eta^2 / (4 * k^2 * sin(theta / 2)^4), given k ≠ 0, sin(theta / 2) ≠ 0)",
        )

    def test_rutherford_at_a_zero_divisor_stays_open(self) -> None:
        for ask in (
            "prove rutherfordabs2(1, 1, 0) = 1^2 / (4 * 1^2 * sin(0 / 2)^4)",
            "prove rutherfordabs2(1, 1, 2 * pi) = 1^2 / (4 * 1^2 * sin(2 * pi / 2)^4)",
            "prove rutherfordabs2(eta, 0, theta) = eta^2 / (4 * 0^2 * sin(theta / 2)^4)",
        ):
            atom = run(ask)
            self.assertTrue(atom.startswith("open("), ask)
            self.assertIn("divides by 0 at this argument", atom)

    def test_rutherford_at_a_nonzero_constant_needs_no_condition(self) -> None:
        self.assertEqual(
            run("prove rutherfordabs2(1, 1, pi) = 1^2 / (4 * 1^2 * sin(pi / 2)^4)"),
            "identity(rutherfordabs2(1, 1, pi) = 1^2 / (4 * 1^2 * sin(pi / 2)^4))",
        )

    def test_gamma_law_needs_eta_nonzero(self) -> None:
        self.assertEqual(
            run("prove gammacabs2(eta) = pi * eta / sinh(pi * eta)"),
            "identity(gammacabs2(eta) = pi * eta / sinh(pi * eta), given eta ≠ 0)",
        )
        self.assertTrue(run("prove gammacabs2(0) = pi * 0 / sinh(pi * 0)").startswith("open("))
        self.assertEqual(
            run("prove gammacabs2(2) = pi * 2 / sinh(pi * 2)"), "identity(gammacabs2(2) = pi * 2 / sinh(pi * 2))"
        )


class ChartConditionTests(unittest.TestCase):
    def test_named_metric_domains(self) -> None:
        self.assertEqual(chart_conditions(parse_term("metric(schwarzschild)")), ("r ≠ 0", "r - 2 * m ≠ 0", "sin(theta) ≠ 0"))
        self.assertEqual(
            chart_conditions(parse_term("metric(flrw, closed)")), ("a(t) ≠ 0", "r ≠ 0", "1 - r^2 ≠ 0", "sin(theta) ≠ 0")
        )
        self.assertEqual(chart_conditions(parse_term("metric(flrw, open)")), ("a(t) ≠ 0", "r ≠ 0", "sin(theta) ≠ 0"))
        self.assertEqual(chart_conditions(parse_term("tetrad(flrw)")), ("a(t) ≠ 0",))
        self.assertEqual(chart_conditions(parse_term("metric(s2, angular)")), ("sin(theta) ≠ 0",))
        self.assertEqual(
            chart_conditions(parse_term("metric(kerr)")),
            ("r^2 + a^2 * cos(theta)^2 ≠ 0", "r^2 - 2 * m * r + a^2 ≠ 0", "sin(theta) ≠ 0"),
        )
        for clean in ("metric(s2, north)", "metric(s2, south)", "metric(minkowski4)", "metric(e2)", "jacobian(transition(r2, xy, uv))"):
            self.assertEqual(chart_conditions(parse_term(clean)), (), clean)

    def test_transition_domains_and_reverse_composition(self) -> None:
        self.assertEqual(chart_conditions(parse_term("transition(s2, north, south)")), ("u^2 + v^2 ≠ 0",))
        self.assertEqual(chart_conditions(parse_term("transition(s2, south, north)")), ("p^2 + q^2 ≠ 0",))
        self.assertEqual(chart_conditions(parse_term("transition(rp1, u0, u1)")), ("t ≠ 0",))
        self.assertEqual(
            chart_conditions(parse_term("compose(transition(s2, south, north), transition(s2, north, south))")),
            ("u^2 + v^2 ≠ 0",),
        )

    def test_powers_of_a_listed_condition_are_dropped(self) -> None:
        self.assertEqual(simplify_conditions(("r ≠ 0", "r^6 ≠ 0")), ("r ≠ 0",))
        self.assertEqual(simplify_conditions(("u^2 + v^2 ≠ 0", "(u^2 + v^2)^2 ≠ 0")), ("u^2 + v^2 ≠ 0",))
        self.assertEqual(simplify_conditions(("r^6 ≠ 0",)), ("r ≠ 0",))
        self.assertEqual(simplify_conditions(("sin(theta)^2 ≠ 0",)), ("sin(theta) ≠ 0",))
        self.assertEqual(simplify_conditions(("(x + 1) * (x - 1)^2 ≠ 0",)), ("(x + 1) * (x - 1)^2 ≠ 0",))
        self.assertEqual(simplify_conditions(("x^2 + 1 ≠ 0",)), ("x^2 + 1 ≠ 0",))
        self.assertEqual(simplify_conditions(("r^0 ≠ 0",)), ("r^0 ≠ 0",))
        self.assertEqual(geometric_conditions(parse_term("kretschmann(metric(schwarzschild))"), parse_term("48 * m^2 / r^6")),
                         ("r ≠ 0", "r - 2 * m ≠ 0", "sin(theta) ≠ 0"))

    def test_conditions_go_inside_only_a_single_call(self) -> None:
        self.assertTrue(_is_single_call("g([[1, 0], [0, 1]])"))
        self.assertTrue(_is_single_call("identity(u, v)"))
        self.assertFalse(_is_single_call("-sin(theta) * coframe(theta) ^ coframe(phi)"))
        self.assertFalse(_is_single_call("f(x) + g(y)"))
        self.assertFalse(_is_single_call("[0, 1]"))

    def test_sphere_transition_results_carry_the_chart_condition(self) -> None:
        self.assertEqual(
            run("prove det(jacobian(transition(s2, north, south))) = -1 / (u^2 + v^2)^2"),
            "identity(det(jacobian(transition(s2, north, south))) = -1 / (u^2 + v^2)^2, given u^2 + v^2 ≠ 0)",
        )
        self.assertEqual(
            run("what is det(jacobian(transition(s2, north, south)))"),
            "rat(-1 / (u^4 + 2 * u^2 * v^2 + v^4), given u^2 + v^2 ≠ 0)",
        )
        self.assertNotIn("given", run("what is metric(s2, north)"))
        self.assertEqual(run("what is jacobian(transition(r2, xy, uv))"), "jac([[1, 1], [1, -1]])")

    def test_a_form_that_is_not_one_call_gets_its_condition_after_it(self) -> None:
        self.assertEqual(
            run("what is hodge(faraday(oneform(1/r, 0, 0, 0, t, r, theta, phi)), schwarzschild)"),
            "-sin(theta) * coframe(theta) ^ coframe(phi), given r ≠ 0, r - 2 * m ≠ 0, sin(theta) ≠ 0",
        )

    def test_flrw_dirac_spinor_gets_its_condition_after_the_list(self) -> None:
        self.assertEqual(
            run("what is dirac(tetrad(flrw), spinor(1, 0, 0, 0))"),
            "[0, 0, -3/2 * d(a(t), t) / a(t), 0], given a(t) ≠ 0",
        )


if __name__ == "__main__":
    unittest.main()
