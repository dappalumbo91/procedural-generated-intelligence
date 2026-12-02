"""Finite-dimensional inner product spaces over Q(i), Q(√d, i), and Q(√d, √e, i)."""

from __future__ import annotations

import unittest

from pgi.engine import unfold
from pgi.math.hilbert import HilbTheorem, eval_hilbert_matrix, pauli
from pgi.math.kernel import KernelError
from pgi.math.syntax import parse_term
from pgi.model import Request


def run(request: Request, **kwargs):
    kwargs.setdefault("use_store", False)
    return unfold(request, **kwargs)


class HilbertTests(unittest.TestCase):
    def test_imaginary_unit_and_complex_arithmetic(self) -> None:
        squared = run(Request(ask="prove i * i = -1", seed=1))
        self.assertEqual(squared.claims[0].atom, "identity(i * i = -1)")
        value = run(Request(ask="what is i * i", seed=1))
        self.assertEqual(value.claims[0].atom, "value(-1)")
        phase = run(Request(ask="what is (1 + i) / sqrt(2)", seed=1))
        self.assertEqual(
            phase.claims[0].atom,
            "cnum(1/2 * sqrt(2) + 1/2 * sqrt(2) * i)",
        )

    def test_inner_product_axioms(self) -> None:
        unit = run(Request(ask="what is inner(ket(0), ket(0))", seed=1))
        self.assertEqual(unit.claims[0].atom, "value(1)")
        orthogonal = run(Request(ask="what is inner(ket(plus), ket(minus))", seed=1))
        self.assertEqual(orthogonal.claims[0].atom, "value(0)")
        linear = run(
            Request(ask="what is inner(ket(0), 2 * ket(0) + i * ket(1))", seed=1)
        )
        self.assertEqual(linear.claims[0].atom, "value(2)")
        second = run(Request(ask="prove inner(ket(0), i * ket(0)) = i", seed=1))
        self.assertEqual(second.claims[0].atom, "identity(inner(ket(0), i * ket(0)) = i)")
        first = run(Request(ask="prove inner(i * ket(0), ket(0)) = -i", seed=1))
        self.assertEqual(
            first.claims[0].atom,
            "identity(inner(i * ket(0), ket(0)) = (-i))",
        )

    def test_gram_schmidt_is_kept_only_when_orthonormal(self) -> None:
        orthonormal = run(Request(ask="what is gramschmidt([[1, 1], [0, 1]])", seed=1))
        self.assertEqual(orthonormal.claims[0].atom, "cmatrix([[1, 0], [0, 1]])")
        hadamard = run(Request(ask="what is gramschmidt([[1, 1], [1, 0]])", seed=1))
        self.assertEqual(
            hadamard.claims[0].atom,
            "cmatrix([[1/2 * sqrt(2), 1/2 * sqrt(2)], [1/2 * sqrt(2), -1/2 * sqrt(2)]])",
        )
        dependent = run(Request(ask="what is gramschmidt([[1, 2], [2, 4]])", seed=1))
        self.assertEqual(
            dependent.claims[0].atom,
            "open(Gram–Schmidt met a linearly dependent vector)",
        )

    def test_hermitian_and_unitary_checks(self) -> None:
        self.assertEqual(
            run(Request(ask="what is hermitian(pauli(y))", seed=1)).claims[0].atom,
            "value(1)",
        )
        self.assertEqual(
            run(Request(ask="what is unitary(pauli(y))", seed=1)).claims[0].atom,
            "value(1)",
        )
        self.assertEqual(
            run(Request(ask="prove dagger(pauli(y)) = pauli(y)", seed=1)).claims[0].atom,
            "identity(dagger(pauli(y)) = pauli(y))",
        )
        self.assertEqual(
            run(Request(ask="prove hermitian([[0, -i], [i, 0]]) = 1", seed=1)).claims[0].atom,
            "identity(hermitian([[0, (-i)], [i, 0]]) = 1)",
        )
        self.assertEqual(
            run(Request(ask="what is hermitian([[0, 1], [0, 0]])", seed=1)).claims[0].atom,
            "value(0)",
        )

    def test_pauli_commutation_and_squares(self) -> None:
        xy = run(
            Request(ask="prove commutator(pauli(x), pauli(y)) = 2 * i * pauli(z)", seed=1)
        )
        self.assertEqual(
            xy.claims[0].atom,
            "identity(commutator(pauli(x), pauli(y)) = 2 * i * pauli(z))",
        )
        yz = run(
            Request(ask="prove commutator(pauli(y), pauli(z)) = 2 * i * pauli(x)", seed=1)
        )
        self.assertEqual(
            yz.claims[0].atom,
            "identity(commutator(pauli(y), pauli(z)) = 2 * i * pauli(x))",
        )
        zx = run(
            Request(ask="prove commutator(pauli(z), pauli(x)) = 2 * i * pauli(y)", seed=1)
        )
        self.assertEqual(
            zx.claims[0].atom,
            "identity(commutator(pauli(z), pauli(x)) = 2 * i * pauli(y))",
        )
        self.assertEqual(
            run(Request(ask="prove pauli(x)^2 = [[1, 0], [0, 1]]", seed=1)).claims[0].atom,
            "identity(pauli(x)^2 = [[1, 0], [0, 1]])",
        )
        self.assertEqual(
            run(Request(ask="what is pauli(x)", seed=1)).claims[0].atom,
            "cmatrix([[0, 1], [1, 0]])",
        )
        self.assertEqual(
            run(Request(ask="what is det([[0, -i], [i, 0]])", seed=1)).claims[0].atom,
            "value(-1)",
        )

    def test_spectral_decomposition_of_a_hermitian_matrix(self) -> None:
        unitary = run(Request(ask="what is spectral(pauli(x))", seed=1))
        self.assertEqual(
            unitary.claims[0].atom,
            "cmatrix([[1/2 * sqrt(2), 1/2 * sqrt(2)], [1/2 * sqrt(2), -1/2 * sqrt(2)]])",
        )
        diagonal = run(Request(ask="what is eigendiag(pauli(x))", seed=1))
        self.assertEqual(diagonal.claims[0].atom, "cmatrix([[1, 0], [0, -1]])")
        rebuilt = run(
            Request(
                ask="prove spectral(pauli(x)) * eigendiag(pauli(x)) * dagger(spectral(pauli(x))) = pauli(x)",
                seed=1,
            )
        )
        self.assertEqual(
            rebuilt.claims[0].atom,
            "identity(spectral(pauli(x)) * eigendiag(pauli(x)) * dagger(spectral(pauli(x))) = pauli(x))",
        )
        not_hermitian = run(Request(ask="what is spectral([[0, 1], [0, 0]])", seed=1))
        self.assertEqual(not_hermitian.claims[0].atom, "open(this matrix is not Hermitian)")
        identity3 = run(
            Request(
                ask="what is spectral([[1, 0, 0], [0, 1, 0], [0, 0, 1]])",
                seed=1,
            )
        )
        self.assertEqual(
            identity3.claims[0].atom,
            "cmatrix([[1, 0, 0], [0, 1, 0], [0, 0, 1]])",
        )
        algebraic = run(
            Request(
                ask="what is eigendiag([[0, 1, 0], [1, 0, 1], [0, 1, 0]])",
                seed=1,
            )
        )
        self.assertEqual(
            algebraic.claims[0].atom,
            "cmatrix([[-sqrt(2), 0, 0], [0, 0, 0], [0, 0, sqrt(2)]])",
        )
        rebuilt3 = run(
            Request(
                ask=(
                    "prove spectral([[0, 1, 0], [1, 0, 1], [0, 1, 0]]) "
                    "* eigendiag([[0, 1, 0], [1, 0, 1], [0, 1, 0]]) "
                    "* dagger(spectral([[0, 1, 0], [1, 0, 1], [0, 1, 0]])) "
                    "= [[0, 1, 0], [1, 0, 1], [0, 1, 0]]"
                ),
                seed=1,
            )
        )
        self.assertEqual(
            rebuilt3.claims[0].atom,
            "identity(spectral([[0, 1, 0], [1, 0, 1], [0, 1, 0]]) * eigendiag([[0, 1, 0], [1, 0, 1], [0, 1, 0]]) * dagger(spectral([[0, 1, 0], [1, 0, 1], [0, 1, 0]])) = [[0, 1, 0], [1, 0, 1], [0, 1, 0]])",
        )
        mixed = run(
            Request(
                ask="what is spectral([[2, 1, 1], [1, 2, 1], [1, 1, 2]])",
                seed=1,
            )
        )
        self.assertEqual(
            mixed.claims[0].atom,
            "cmatrix([[-1/2 * sqrt(2), -1/6 * sqrt(6), 1/3 * sqrt(3)], [1/2 * sqrt(2), -1/6 * sqrt(6), 1/3 * sqrt(3)], [0, 1/3 * sqrt(6), 1/3 * sqrt(3)]])",
        )
        mixed_diag = run(
            Request(
                ask="what is eigendiag([[2, 1, 1], [1, 2, 1], [1, 1, 2]])",
                seed=1,
            )
        )
        self.assertEqual(
            mixed_diag.claims[0].atom,
            "cmatrix([[1, 0, 0], [0, 1, 0], [0, 0, 4]])",
        )
        mixed_rebuilt = run(
            Request(
                ask=(
                    "prove spectral([[2, 1, 1], [1, 2, 1], [1, 1, 2]]) "
                    "* eigendiag([[2, 1, 1], [1, 2, 1], [1, 1, 2]]) "
                    "* dagger(spectral([[2, 1, 1], [1, 2, 1], [1, 1, 2]])) "
                    "= [[2, 1, 1], [1, 2, 1], [1, 1, 2]]"
                ),
                seed=1,
            )
        )
        self.assertEqual(
            mixed_rebuilt.claims[0].atom,
            "identity(spectral([[2, 1, 1], [1, 2, 1], [1, 1, 2]]) * eigendiag([[2, 1, 1], [1, 2, 1], [1, 1, 2]]) * dagger(spectral([[2, 1, 1], [1, 2, 1], [1, 1, 2]])) = [[2, 1, 1], [1, 2, 1], [1, 1, 2]])",
        )

    def test_cubic_algebraic_hermitian_spectrum(self) -> None:
        matrix = "[[0, 1, 0], [1, 0, 1], [0, 1, 1]]"
        diagonal = run(Request(ask=f"what is eigendiag({matrix})", seed=1))
        self.assertEqual(
            diagonal.claims[0].atom,
            "cmatrix([[root(x^3 - x^2 - 2 * x + 1, 1), 0, 0], [0, root(x^3 - x^2 - 2 * x + 1, 2), 0], [0, 0, root(x^3 - x^2 - 2 * x + 1, 3)]])",
        )
        unitary = run(Request(ask=f"what is spectral({matrix})", seed=1))
        self.assertEqual(
            unitary.claims[0].atom,
            "cmatrix([[6/7 - 1/7 * root(x^3 - x^2 - 2 * x + 1, 1) - 2/7 * root(x^3 - x^2 - 2 * x + 1, 1)^2, 6/7 - 1/7 * root(x^3 - x^2 - 2 * x + 1, 2) - 2/7 * root(x^3 - x^2 - 2 * x + 1, 2)^2, 6/7 - 1/7 * root(x^3 - x^2 - 2 * x + 1, 3) - 2/7 * root(x^3 - x^2 - 2 * x + 1, 3)^2], [2/7 + 2/7 * root(x^3 - x^2 - 2 * x + 1, 1) - 3/7 * root(x^3 - x^2 - 2 * x + 1, 1)^2, 2/7 + 2/7 * root(x^3 - x^2 - 2 * x + 1, 2) - 3/7 * root(x^3 - x^2 - 2 * x + 1, 2)^2, 2/7 + 2/7 * root(x^3 - x^2 - 2 * x + 1, 3) - 3/7 * root(x^3 - x^2 - 2 * x + 1, 3)^2], [-3/7 - 3/7 * root(x^3 - x^2 - 2 * x + 1, 1) + 1/7 * root(x^3 - x^2 - 2 * x + 1, 1)^2, -3/7 - 3/7 * root(x^3 - x^2 - 2 * x + 1, 2) + 1/7 * root(x^3 - x^2 - 2 * x + 1, 2)^2, -3/7 - 3/7 * root(x^3 - x^2 - 2 * x + 1, 3) + 1/7 * root(x^3 - x^2 - 2 * x + 1, 3)^2]])",
        )
        rebuilt = run(
            Request(
                ask=(
                    f"prove spectral({matrix}) * eigendiag({matrix}) * dagger(spectral({matrix})) "
                    f"= {matrix}"
                ),
                seed=1,
            )
        )
        self.assertEqual(
            rebuilt.claims[0].atom,
            f"identity(spectral({matrix}) * eigendiag({matrix}) * dagger(spectral({matrix})) = {matrix})",
        )
        false = run(
            Request(
                ask=(
                    f"prove spectral({matrix}) * eigendiag({matrix}) * dagger(spectral({matrix})) "
                    "= [[1, 0, 0], [0, 1, 0], [0, 0, 1]]"
                ),
                seed=1,
            )
        )
        self.assertTrue(false.claims[0].atom.startswith("open("))
        unitary_flag = run(Request(ask=f"what is unitary(spectral({matrix}))", seed=1))
        self.assertEqual(unitary_flag.claims[0].atom, "value(1)")

    def test_cubic_factor_that_does_not_fill_the_order(self) -> None:
        matrix = "[[2, 0, 0, 0], [0, 0, 1, 0], [0, 1, 0, 1], [0, 0, 1, 1]]"
        diagonal = run(Request(ask=f"what is eigendiag({matrix})", seed=1))
        self.assertEqual(
            diagonal.claims[0].atom,
            "cmatrix([[root(x^3 - x^2 - 2 * x + 1, 1), 0, 0, 0], [0, root(x^3 - x^2 - 2 * x + 1, 2), 0, 0], [0, 0, root(x^3 - x^2 - 2 * x + 1, 3), 0], [0, 0, 0, 2]])",
        )
        unitary = run(Request(ask=f"what is spectral({matrix})", seed=1))
        self.assertEqual(
            unitary.claims[0].atom,
            "cmatrix([[0, 0, 0, 1], [6/7 - 1/7 * root(x^3 - x^2 - 2 * x + 1, 1) - 2/7 * root(x^3 - x^2 - 2 * x + 1, 1)^2, 6/7 - 1/7 * root(x^3 - x^2 - 2 * x + 1, 2) - 2/7 * root(x^3 - x^2 - 2 * x + 1, 2)^2, 6/7 - 1/7 * root(x^3 - x^2 - 2 * x + 1, 3) - 2/7 * root(x^3 - x^2 - 2 * x + 1, 3)^2, 0], [2/7 + 2/7 * root(x^3 - x^2 - 2 * x + 1, 1) - 3/7 * root(x^3 - x^2 - 2 * x + 1, 1)^2, 2/7 + 2/7 * root(x^3 - x^2 - 2 * x + 1, 2) - 3/7 * root(x^3 - x^2 - 2 * x + 1, 2)^2, 2/7 + 2/7 * root(x^3 - x^2 - 2 * x + 1, 3) - 3/7 * root(x^3 - x^2 - 2 * x + 1, 3)^2, 0], [-3/7 - 3/7 * root(x^3 - x^2 - 2 * x + 1, 1) + 1/7 * root(x^3 - x^2 - 2 * x + 1, 1)^2, -3/7 - 3/7 * root(x^3 - x^2 - 2 * x + 1, 2) + 1/7 * root(x^3 - x^2 - 2 * x + 1, 2)^2, -3/7 - 3/7 * root(x^3 - x^2 - 2 * x + 1, 3) + 1/7 * root(x^3 - x^2 - 2 * x + 1, 3)^2, 0]])",
        )
        rebuilt = run(
            Request(
                ask=(
                    f"prove spectral({matrix}) * eigendiag({matrix}) * dagger(spectral({matrix})) "
                    f"= {matrix}"
                ),
                seed=1,
            )
        )
        self.assertEqual(
            rebuilt.claims[0].atom,
            f"identity(spectral({matrix}) * eigendiag({matrix}) * dagger(spectral({matrix})) = {matrix})",
        )
        unitary_flag = run(Request(ask=f"what is unitary(spectral({matrix}))", seed=1))
        self.assertEqual(unitary_flag.claims[0].atom, "value(1)")

    def test_tensor_products_and_spin_half(self) -> None:

        product = run(Request(ask="what is tensor(ket(0), ket(1))", seed=1))
        self.assertEqual(product.claims[0].atom, "cmatrix([[0], [1], [0], [0]])")
        identity = run(
            Request(
                ask="prove tensor([[1, 0], [0, 1]], [[1, 0], [0, 1]]) = [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]",
                seed=1,
            )
        )
        self.assertEqual(
            identity.claims[0].atom,
            "identity(tensor([[1, 0], [0, 1]], [[1, 0], [0, 1]]) = [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]])",
        )
        plus = run(Request(ask="what is ket(plus)", seed=1))
        self.assertEqual(
            plus.claims[0].atom,
            "cmatrix([[1/2 * sqrt(2)], [1/2 * sqrt(2)]])",
        )
        eigen_plus = run(Request(ask="prove pauli(x) * ket(plus) = ket(plus)", seed=1))
        self.assertEqual(
            eigen_plus.claims[0].atom,
            "identity(pauli(x) * ket(+) = ket(+))",
        )
        eigen_minus = run(
            Request(ask="prove pauli(x) * ket(minus) = -1 * ket(minus)", seed=1)
        )
        self.assertEqual(
            eigen_minus.claims[0].atom,
            "identity(pauli(x) * ket(-) = -1 * ket(-))",
        )
        up = run(Request(ask="prove pauli(z) * ket(0) = ket(0)", seed=1))
        self.assertEqual(up.claims[0].atom, "identity(pauli(z) * ket(0) = ket(0))")

    def test_polynomial_variable_i_is_not_stolen(self) -> None:
        derivative = run(Request(ask="what is d(i^2, i)", seed=1))
        self.assertEqual(derivative.claims[0].atom, "poly(2 * i)")
        rational = run(Request(ask="what is det([[1, 2], [3, 4]])", seed=1))
        self.assertEqual(rational.claims[0].atom, "value(-2)")

    def test_hilbert_results_refuse_forgery(self) -> None:
        origin = parse_term("pauli(x)")
        actual = eval_hilbert_matrix(origin)
        with self.assertRaises(KernelError):
            HilbTheorem(pauli("z"), origin)
        self.assertEqual(actual.rows, pauli("x").rows)
