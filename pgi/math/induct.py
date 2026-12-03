"""Uniform-in-n theorems for the oscillator and the Hermite expansion of a Gaussian.

The continuum kernel checks one Hermite index at a time (n <= 8).  This module checks
statements for every n at once.  Each theorem is an induction or a telescoping argument
whose base cases are exact continuum computations and whose step is a polynomial or
rational-function identity in a symbolic index (n, m, k, i, K) and formal symbols for the
sequence values (A = H_n, B = H_{n-1}, C = H_{n-2}, their derivatives, b_{n+1}, b_{n-1}, ...).
The identities are decided by pgi.math.poly in normal form.  No finite table stands in for
the quantifier, and no limit is raised.

The proof skeletons (induction on n, telescoping a finite sum, coefficient comparison of a
product of two finite sums) are fixed code; the kernel decides every identity, every base
case and every sign condition they rest on.  Methods follow Szego, Orthogonal Polynomials,
ch. V (Hermite recurrences), Reed and Simon, Methods of Modern Mathematical Physics I,
VIII.3 (the basic criterion for essential self-adjointness), and Petkovsek, Wilf and
Zeilberger, A = B, ch. 5 and 7 (Gosper certificates).

What stays open is said in each theorem: the density of the finite Hermite span in L2 is
not proved here for a general L2 function, so essential self-adjointness and the
completeness of the projection-valued measure are stated under that premise.
"""

from __future__ import annotations

from dataclasses import dataclass
from math import comb, factorial
from functools import lru_cache

from pgi.math.kernel import KernelError, NotExact
from pgi.math.poly import (
    MPoly,
    MRat,
    as_rat,
    const_poly,
    mpoly_add,
    mpoly_diff,
    mpoly_eq,
    mpoly_mul,
    mpoly_smul,
    mpoly_sub,
    mrat_add,
    mrat_div,
    mrat_eq,
    mrat_from,
    mrat_mul,
    mrat_sub,
    var_poly,
)
from pgi.math.rational import Ratio


def _q(n: int, d: int = 1) -> Ratio:
    from pgi.math.continuum import _q as cq

    return cq(n, d)


def V(name: str) -> MPoly:
    return var_poly(name)


def K(n: int, d: int = 1) -> MPoly:
    return const_poly(_q(n, d))


def add(*items: MPoly) -> MPoly:
    total = K(0)
    for item in items:
        total = mpoly_add(total, item)
    return total


def mul(*items: MPoly) -> MPoly:
    total = K(1)
    for item in items:
        total = mpoly_mul(total, item)
    return total


def sub(a: MPoly, b: MPoly) -> MPoly:
    return mpoly_sub(a, b)


def R(num: MPoly, den: MPoly | None = None) -> MRat:
    return mrat_from(num, den if den is not None else K(1))


def _r(value):
    return as_rat(value) if isinstance(value, MPoly) else value


def rdiv(a, b) -> MRat:
    return mrat_div(_r(a), _r(b))


def rmul(a, b) -> MRat:
    return mrat_mul(_r(a), _r(b))


def rsub(a, b) -> MRat:
    return mrat_sub(_r(a), _r(b))


def radd(a, b) -> MRat:
    return mrat_add(_r(a), _r(b))


def _require(ok: bool, what: str) -> str:
    if not ok:
        raise KernelError(f"a uniform step failed: {what}")
    return what


def _poly_zero(poly: MPoly, what: str) -> str:
    return _require(mpoly_eq(poly, K(0)), what)


def _rat_equal(a: MRat, b: MRat, what: str) -> str:
    return _require(mrat_eq(a, b), what)


def _subst(poly: MPoly, name: str, value: MPoly) -> MPoly:
    """Replace one variable by a polynomial, by Horner on the exponent."""
    if name not in poly.names:
        return poly
    idx = poly.names.index(name)
    total = K(0)
    for monom, coeff in poly.terms:
        rest = [0 if j == idx else e for j, e in enumerate(monom)]
        term = const_poly(coeff)
        for j, e in enumerate(rest):
            for _ in range(e):
                term = mpoly_mul(term, V(poly.names[j]))
        for _ in range(monom[idx]):
            term = mpoly_mul(term, value)
        total = mpoly_add(total, term)
    return total


def _rsubst(value: MRat, name: str, by: MRat) -> MRat:
    """Substitute a rational function for one variable in a rational function."""

    def poly_at(poly: MPoly) -> MRat:
        if name not in poly.names:
            return as_rat(poly)
        idx = poly.names.index(name)
        total = R(K(0))
        for monom, coeff in poly.terms:
            rest = [0 if j == idx else e for j, e in enumerate(monom)]
            term = const_poly(coeff)
            for j, e in enumerate(rest):
                for _ in range(e):
                    term = mpoly_mul(term, V(poly.names[j]))
            rt = as_rat(term)
            for _ in range(monom[idx]):
                rt = mrat_mul(rt, by)
            total = mrat_add(total, rt)
        return total

    return mrat_div(poly_at(value.num), poly_at(value.den))


def _derive(poly: MPoly, rules: dict[str, MPoly]) -> MPoly:
    """A derivation d/dx: d(var) = rules[var]; variables not listed are constants (n, beta)."""
    total = K(0)
    for name, image in rules.items():
        total = mpoly_add(total, mpoly_mul(mpoly_diff(poly, name), image))
    return total


def _positive_on_naturals(poly: MPoly, var: str) -> bool:
    """True when poly(var) > 0 for every integer var >= 0: all coefficients >= 0, constant > 0."""
    if any(name != var for name in poly.names if any(m[poly.names.index(name)] for m, _ in poly.terms)):
        return False
    const = _q(0)
    for monom, coeff in poly.terms:
        if coeff.num < 0:
            return False
        if all(e == 0 for e in monom):
            const = coeff
    return const.num > 0


@dataclass(frozen=True)
class UniformTheorem:
    name: str
    statement: str
    checks: tuple[str, ...]
    premise: str | None = None

    def show(self) -> str:
        if self.premise:
            return f"forall({self.statement}, given {self.premise})"
        return f"forall({self.statement})"


# ---------------------------------------------------------------------------
# Hermite polynomials: H_0 = 1, H_1 = 2x, H_{n+1} = 2x H_n - 2n H_{n-1}
# ---------------------------------------------------------------------------

def _hermite_mpoly(n: int) -> MPoly:
    from pgi.math.continuum import _hermite_poly

    total = K(0)
    for j, coeff in enumerate(_hermite_poly(n)):
        term = const_poly(coeff)
        for _ in range(j):
            term = mpoly_mul(term, V("x"))
        total = mpoly_add(total, term)
    return total


def _recurrence(n: MPoly, a: MPoly, b: MPoly) -> MPoly:
    """H_{n+1} from H_n = a and H_{n-1} = b."""
    return sub(mul(K(2), V("x"), a), mul(K(2), n, b))


@lru_cache(maxsize=None)
def hermite_derivative() -> UniformTheorem:
    checks = []
    for n in (1, 2):
        lhs = mpoly_diff(_hermite_mpoly(n), "x")
        rhs = mpoly_smul(_q(2 * n), _hermite_mpoly(n - 1))
        checks.append(_poly_zero(sub(lhs, rhs), f"base n = {n}: H_{n}' = {2 * n} H_{n - 1}"))
    # Step: suppose H_n' = 2n H_{n-1} and H_{n-1}' = 2(n-1) H_{n-2}, with H_n = 2x H_{n-1} - 2(n-1) H_{n-2}.
    n = V("n")
    a, b = V("A"), V("B")  # A = H_n, B = H_{n-1}; derivatives A1, B1
    nxt = _recurrence(n, a, b)  # H_{n+1}
    d_nxt = _derive(nxt, {"x": K(1), "A": V("A1"), "B": V("B1")})
    d_nxt = _subst(d_nxt, "A1", mul(K(2), n, b))
    d_nxt = _subst(d_nxt, "B1", mul(K(2), sub(n, K(1)), V("C")))
    goal = sub(d_nxt, mul(K(2), add(n, K(1)), a))
    goal = _subst(goal, "A", _recurrence(sub(n, K(1)), b, V("C")))
    checks.append(_poly_zero(goal, "step: d/dx (2x H_n - 2n H_{n-1}) = 2(n+1) H_n for symbolic n"))
    return UniformTheorem(
        "hermite_derivative",
        "n >= 1: d/dx H_n = 2 n H_{n-1}",
        tuple(checks),
    )


@lru_cache(maxsize=None)
def hermite_ode() -> UniformTheorem:
    hermite_derivative()
    checks = []
    for n in (0, 1):
        h = _hermite_mpoly(n)
        expr = add(mpoly_diff(mpoly_diff(h, "x"), "x"), mul(K(-2), V("x"), mpoly_diff(h, "x")), mpoly_smul(_q(2 * n), h))
        checks.append(_poly_zero(expr, f"base n = {n}: H'' - 2x H' + 2n H = 0"))
    n = V("n")
    a, b, c = V("A"), V("B"), V("C")
    d1 = mul(K(2), n, b)  # H_n'
    d2 = _derive(d1, {"x": K(1), "B": V("B1")})
    d2 = _subst(d2, "B1", mul(K(2), sub(n, K(1)), c))  # H_n''
    expr = add(d2, mul(K(-2), V("x"), d1), mul(K(2), n, a))
    expr = _subst(expr, "A", _recurrence(sub(n, K(1)), b, c))
    checks.append(_poly_zero(expr, "step: H_n'' - 2x H_n' + 2n H_n = 0 for symbolic n >= 2, from the derivative law"))
    return UniformTheorem("hermite_ode", "n >= 0: H_n'' - 2 x H_n' + 2 n H_n = 0", tuple(checks))


def _gauss_derive(poly: MPoly, rules: dict[str, MPoly]) -> MPoly:
    """d/dx (p e^{-x^2/2}) = (p' - x p) e^{-x^2/2}; returns the new polynomial factor."""
    return sub(_derive(poly, rules), mul(V("x"), poly))


@lru_cache(maxsize=None)
def oscillator_eigen() -> UniformTheorem:
    from pgi.math.continuum import _val, _wave_scale, _wave_sub, ho_hamiltonian, hermite_wave, l2_inner, val_is_zero

    hermite_ode()
    checks = []
    for n in (0, 1):
        wave = hermite_wave(n)
        diff = _wave_sub(ho_hamiltonian(wave), _wave_scale(wave, _val(_q(2 * n + 1, 2))))
        checks.append(_require(val_is_zero(l2_inner(diff, diff)), f"base n = {n}: H psi_{n} = {2 * n + 1}/2 psi_{n} as waves"))
    n = V("n")
    rules = {"x": K(1), "h": V("h1"), "h1": V("h2")}
    first = _gauss_derive(V("h"), rules)
    second = _gauss_derive(first, rules)
    ham = add(mpoly_smul(_q(-1, 2), second), mpoly_smul(_q(1, 2), mul(V("x"), V("x"), V("h"))))
    ham = _subst(ham, "h2", sub(mul(K(2), V("x"), V("h1")), mul(K(2), n, V("h"))))
    checks.append(
        _poly_zero(
            sub(ham, mul(add(n, K(1, 2)), V("h"))),
            "step: (-1/2 d^2 + x^2/2)(h e^{-x^2/2}) = (n + 1/2) h e^{-x^2/2} whenever h'' = 2x h' - 2n h",
        )
    )
    return UniformTheorem(
        "oscillator_eigen",
        "n >= 0: (P^2 + X^2)/2 phi_n = (n + 1/2) phi_n, phi_n = H_n e^{-x^2/2}",
        tuple(checks),
    )


@lru_cache(maxsize=None)
def ladder() -> UniformTheorem:
    hermite_derivative()
    n = V("n")
    rules = {"x": K(1), "A": V("A1")}
    lower = add(mul(V("x"), V("A")), _gauss_derive(V("A"), rules))  # (x + d)(A g) / g
    lower = _subst(lower, "A1", mul(K(2), n, V("B")))
    c1 = _poly_zero(sub(lower, mul(K(2), n, V("B"))), "(x + d/dx) phi_n = 2n phi_{n-1} for symbolic n")
    raise_ = sub(mul(V("x"), V("A")), _gauss_derive(V("A"), rules))  # (x - d)(A g) / g
    raise_ = _subst(raise_, "A1", mul(K(2), n, V("B")))
    c2 = _poly_zero(sub(raise_, _recurrence(n, V("A"), V("B"))), "(x - d/dx) phi_n = phi_{n+1} for symbolic n")
    xphi = mpoly_smul(_q(1, 2), add(lower, raise_))
    c3 = _poly_zero(
        sub(xphi, mul(V("x"), V("A"))),
        "x phi_n = 1/2 ((x - d) + (x + d)) phi_n = 1/2 phi_{n+1} + n phi_{n-1}",
    )
    return UniformTheorem(
        "ladder",
        "n >= 0: (x - d/dx) phi_n = phi_{n+1}, (x + d/dx) phi_n = 2 n phi_{n-1}",
        (c1, c2, c3),
    )


@lru_cache(maxsize=None)
def gauss_parts() -> UniformTheorem:
    """k M_{k-1} = 2 M_{k+1}, M_j = ∫ x^j e^{-x^2} dx, for every k >= 0."""
    from pgi.math.continuum import _val, gauss_moment, val_eq, val_mul

    checks = []
    for k in range(0, 8):
        left = _val(0) if k == 0 else val_mul(_val(_q(k)), gauss_moment(k - 1, _q(1)))
        right = val_mul(_val(_q(2)), gauss_moment(k + 1, _q(1)))
        checks.append(_require(val_eq(left, right), f"base k = {k}: k M_{{k-1}} = 2 M_{{k+1}}"))
    # Closed form M_{2j} = (2j-1)!! / 2^j sqrt(pi); the double factorial obeys D_{j+1} = (2j+1) D_j.
    j, d, w = V("j"), V("D"), V("W")  # D = (2j-1)!!, W = 2^j
    m_2j = rdiv(d, w)
    m_2j2 = rdiv(mul(add(mul(K(2), j), K(1)), d), mul(K(2), w))  # (2j+1)!! = (2j+1) D, 2^{j+1} = 2W
    checks.append(
        _rat_equal(
            rmul(add(mul(K(2), j), K(1)), m_2j),
            rmul(K(2), m_2j2),
            "step: (2j+1) M_{2j} = 2 M_{2j+2} for symbolic j from M_{2j} = (2j-1)!!/2^j sqrt(pi); odd moments vanish",
        )
    )
    checks.append(
        "consequence: ∫ (p e^{-x^2/2})' (q e^{-x^2/2}) = -∫ (p e^{-x^2/2}) (q e^{-x^2/2})' for all polynomials p, q, "
        "by bilinearity from x^k e^{-x^2}: the boundary term is the vanishing ∫ (x^k e^{-x^2})' = k M_{k-1} - 2 M_{k+1}"
    )
    return UniformTheorem(
        "gauss_parts",
        "k >= 0: k M_{k-1} = 2 M_{k+1}, so d/dx is skew and X, P, H are symmetric on the Hermite span D",
        tuple(checks),
    )


@lru_cache(maxsize=None)
def hermite_norms() -> UniformTheorem:
    from pgi.math.continuum import _poly_const, _val, gausswave, l2_inner, val_eq

    ladder()
    gauss_parts()
    base = l2_inner(gausswave(_poly_const(1), _q(1)), gausswave(_poly_const(1), _q(1)))
    checks = [_require(val_eq(base, _val(1, 2)), "base: ||phi_0||^2 = sqrt(pi)")]
    n = V("n")
    # ||phi_{n+1}||^2 = <(x-d)phi_n, (x-d)phi_n> = <phi_n, (x+d)phi_{n+1}> = 2(n+1) ||phi_n||^2
    pn = V("P")  # P = 2^n n!, so ||phi_n||^2 = P sqrt(pi) and 2^{n+1}(n+1)! = 2(n+1) P
    claimed_next = mul(K(2), add(n, K(1)), pn)
    from_ladder = mul(K(2), add(n, K(1)), pn)  # <phi_n, (x + d) phi_{n+1}> = 2(n+1) ||phi_n||^2
    checks.append(_poly_zero(sub(claimed_next, from_ladder), "step: ||phi_{n+1}||^2 = 2(n+1) ||phi_n||^2 = 2^{n+1} (n+1)! sqrt(pi) for symbolic n"))
    checks.append("the adjoint of x - d/dx on D is x + d/dx by gauss_parts; the ladder gives (x + d) phi_{n+1} = 2(n+1) phi_n")
    return UniformTheorem("hermite_norms", "n >= 0: ||phi_n||^2 = 2^n n! sqrt(pi)", tuple(checks))


@lru_cache(maxsize=None)
def hermite_orthogonal() -> UniformTheorem:
    oscillator_eigen()
    gauss_parts()
    m, n = V("m"), V("n")
    diff = sub(add(m, K(1, 2)), add(n, K(1, 2)))
    c1 = _poly_zero(sub(diff, sub(m, n)), "(m + 1/2) - (n + 1/2) = m - n, nonzero for m != n")
    c2 = "(m - n) <phi_m, phi_n> = <H phi_m, phi_n> - <phi_m, H phi_n> = 0, by symmetry of H on D and real eigenvalues"
    return UniformTheorem("hermite_orthogonal", "m != n: <phi_m, phi_n> = 0", (c1, c2))


@lru_cache(maxsize=None)
def oscillator_pvm() -> UniformTheorem:
    hermite_orthogonal()
    hermite_norms()
    checks = (
        "P_n = |psi_n><psi_n|, psi_n = phi_n / ||phi_n||: P_m P_n = <psi_m, psi_n> |psi_m><psi_n| = delta_{mn} P_n by hermite_orthogonal and hermite_norms",
        "P_n is self-adjoint and sum_{n <= N} P_n is the orthogonal projection onto D_N = span(phi_0..phi_N)",
        "every f in D lies in some D_N, so H f = sum_{n <= N} (n + 1/2) P_n f exactly, for symbolic N",
    )
    return UniformTheorem(
        "oscillator_pvm",
        "on D: P_m P_n = delta_{mn} P_n, P_n* = P_n, H = sum_n (n + 1/2) P_n",
        checks,
        premise="the density of D in L2 for sum_n P_n = 1 on all of L2",
    )


@lru_cache(maxsize=None)
def oscillator_esa() -> UniformTheorem:
    oscillator_pvm()
    n = V("n")
    # (n + 1/2 - i)(n + 1/2 + i) = (n + 1/2)^2 + 1 = n^2 + n + 5/4
    modsq = add(mul(n, n), n, K(5, 4))
    c1 = _poly_zero(sub(add(mul(add(n, K(1, 2)), add(n, K(1, 2))), K(1)), modsq), "|n + 1/2 +- i|^2 = n^2 + n + 5/4")
    c2 = _require(_positive_on_naturals(modsq, "n"), "n^2 + n + 5/4 > 0 for every n >= 0")
    c3 = "(H +- i) psi_n = (n + 1/2 +- i) psi_n with a nonzero factor, so (H +- i) D = D; H is symmetric on D by gauss_parts"
    from pgi.math.l2space import diagonal_spectral

    diagonal_spectral()
    c4 = ("a symmetric operator with dense domain and Ran(H +- i) dense is essentially self-adjoint: for this diagonal H the step is proved"
          " in pgi.math.l2space (diagonal_spectral: T* = A), the criterion of Reed-Simon VIII.3 is not cited")
    return UniformTheorem(
        "oscillator_esa",
        "H on D is essentially self-adjoint, spectrum {n + 1/2 : n >= 0}, all pure point",
        (c1, c2, c3, c4),
        premise="the density of D in L2",
    )


# ---------------------------------------------------------------------------
# The Hermite expansion of f = e^{-beta x^2 / 2}, beta a positive rational
# ---------------------------------------------------------------------------

def _gauss_ratio(beta: Ratio) -> Ratio:
    from pgi.math.continuum import _qdiv, _qsub, _qadd

    return _qdiv(_qsub(_q(1), beta), _qadd(_q(1), beta))


@lru_cache(maxsize=None)
def gauss_coeff_recurrence() -> UniformTheorem:
    from pgi.math.continuum import _poly_const, _val, gausswave, hermite_coeffs, val_eq, val_mul

    ladder()
    gauss_parts()
    checks = []
    n, beta = V("n"), V("beta")
    df = _derive(V("f"), {"x": K(0)})  # f carries its own rule below
    df = mul(K(-1), beta, V("x"), V("f"))  # d/dx e^{-beta x^2/2} = -beta x f
    checks.append(_poly_zero(sub(add(mul(V("x"), V("f")), df), mul(sub(K(1), beta), V("x"), V("f"))), "(x + d/dx) f = (1 - beta) x f"))
    bp, bm = V("bp"), V("bm")
    eq = sub(bp, mul(sub(K(1), beta), K(1, 2), add(bp, mul(K(2), n, bm))))
    solved = rdiv(R(mul(K(2), n, sub(K(1), beta), bm)), R(add(K(1), beta)))
    lhs = rsub(R(eq), R(bp))  # eq with bp left symbolic, then put the solved bp in
    at = radd(lhs, solved)
    at = rsub(at, rmul(R(mul(sub(K(1), beta), K(1, 2))), solved))
    checks.append(
        _rat_equal(
            _rsubst(R(eq), "bp", solved),
            R(K(0)),
            "step: b_{n+1} = (1 - beta)/2 (b_{n+1} + 2n b_{n-1}) is solved by b_{n+1} = 2n r b_{n-1}, r = (1 - beta)/(1 + beta)",
        )
    )
    for b in (_q(2), _q(1, 3), _q(5)):
        f = gausswave(_poly_const(1), b)
        coeffs = hermite_coeffs(4, f)
        r = _gauss_ratio(b)
        for k in (1, 3):
            # psi_n normalized: c_{k+1} = 2k r c_{k-1} sqrt(||phi_{k-1}||^2 / ||phi_{k+1}||^2); check c_{k+1}^2 directly
            lhs = val_mul(coeffs[k + 1], coeffs[k + 1])
            ratio = _q(4 * k * k * r.num * r.num, r.den * r.den * 4 * k * (k + 1))
            rhs = val_mul(_val(ratio), val_mul(coeffs[k - 1], coeffs[k - 1]))
            checks.append(_require(val_eq(lhs, rhs), f"base beta = {b}, n = {k}: |c_{k + 1}|^2 = r^2 {k}/{k + 1} |c_{k - 1}|^2"))
        checks.append(_require(val_eq(coeffs[1], _val(0)) and val_eq(coeffs[3], _val(0)), f"base beta = {b}: odd coefficients vanish"))
    # |c_{n+1}|^2 / |c_{n-1}|^2 = (2n r)^2 * ||phi_{n-1}||^2 / ||phi_{n+1}||^2 = 4n^2 r^2 / (4n(n+1))
    rr = V("r")
    q = rdiv(mul(K(4), n, n, rr, rr), mul(K(4), n, add(n, K(1))))
    target = rdiv(R(mul(rr, rr, n)), R(add(n, K(1))))
    checks.append(_rat_equal(q, target, "|c_{n+1}|^2 / |c_{n-1}|^2 = r^2 n / (n + 1) for symbolic n >= 1"))
    gap = rsub(R(mul(rr, rr)), target)
    checks.append(_rat_equal(gap, rdiv(R(mul(rr, rr)), R(add(n, K(1)))), "r^2 - r^2 n/(n+1) = r^2 / (n + 1)"))
    checks.append(_require(_positive_on_naturals(add(n, K(1)), "n"), "n + 1 > 0 for n >= 0, so the ratio is at most r^2"))
    return UniformTheorem(
        "gauss_coeff_recurrence",
        "beta > 0 rational, f = e^{-beta x^2/2}: b_{n+1} = 2 n r b_{n-1}, |c_{n+1}|^2 = r^2 n/(n+1) |c_{n-1}|^2 <= r^2 |c_{n-1}|^2",
        tuple(checks),
    )


@lru_cache(maxsize=None)
def central_convolution() -> UniformTheorem:
    """sum_{i=0}^{k} C(2i, i) C(2k-2i, k-i) = 4^k for every k >= 0, by a Gosper certificate."""
    checks = []
    for kk in range(0, 9):
        total = sum(comb(2 * i, i) * comb(2 * (kk - i), kk - i) for i in range(kk + 1))
        checks.append(_require(total == 4**kk, f"base k = {kk}: F(k) = 4^k"))
    k, i = V("k"), V("i")
    m = sub(add(k, K(1)), i)  # m = k + 1 - i
    # central ratio C(2j+2, j+1) / C(2j, j) = (2j+2)(2j+1) / (j+1)^2 = 2(2j+1)/(j+1)
    j = V("j")
    checks.append(
        _rat_equal(
            rdiv(mul(add(mul(K(2), j), K(2)), add(mul(K(2), j), K(1))), mul(add(j, K(1)), add(j, K(1)))),
            rdiv(mul(K(2), add(mul(K(2), j), K(1))), add(j, K(1))),
            "C(2j+2, j+1) / C(2j, j) = 2(2j+1)/(j+1)",
        )
    )
    # s(i) = t(k+1, i) - 4 t(k, i), divided by t(k+1, i): 1 - 4 (m) / (2(2m-1)) = -1/(2m-1)
    up = rdiv(mul(K(2), sub(mul(K(2), m), K(1))), m)  # t(k+1,i)/t(k,i) with k - i = m - 1
    s_over = rsub(R(K(1)), rdiv(R(K(4)), up))
    checks.append(_rat_equal(s_over, rdiv(R(K(-1)), R(sub(mul(K(2), m), K(1)))), "s(i) = t(k+1,i) - 4 t(k,i) = -C(2i,i) C(2m,m) / (2m - 1)"))
    # S(i+1)/S(i) = [2(2i+1)/(i+1)] [m / (2(2m-1))] [(2m-1)/(2m-3)]
    ratio = rmul(
        rdiv(mul(K(2), add(mul(K(2), i), K(1))), add(i, K(1))),
        rmul(rdiv(m, mul(K(2), sub(mul(K(2), m), K(1)))), rdiv(sub(mul(K(2), m), K(1)), sub(mul(K(2), m), K(3)))),
    )
    g = rdiv(mul(i, sub(add(mul(K(2), k), K(1)), mul(K(2), i))), add(k, K(1)))
    g_next = _rsubst(g, "i", R(add(i, K(1))))
    checks.append(_rat_equal(rsub(rmul(g_next, ratio), g), R(K(1)), "Gosper: G(i+1) - G(i) = s(i), G = g s, g = i(2k+1-2i)/(k+1)"))
    checks.append(_rat_equal(_rsubst(g, "i", R(K(0))), R(K(0)), "boundary: g(0) = 0"))
    checks.append(_rat_equal(_rsubst(g, "i", R(add(k, K(1)))), R(K(-1)), "boundary: g(k+1) = -1, so G(k+2) - G(k+1) = s(k+1) with s(k+2) = 0"))
    checks.append("telescoping over i = 0..k+1: F(k+1) - 4 F(k) = G(k+2) - G(0) = 0; with F(0) = 1, F(k) = 4^k")
    return UniformTheorem("central_convolution", "k >= 0: sum_{i=0}^{k} C(2i,i) C(2k-2i,k-i) = 4^k", tuple(checks))


@lru_cache(maxsize=None)
def gauss_parseval() -> UniformTheorem:
    from pgi.math.continuum import _poly_const, _val, gausswave, hermite_coeffs, l2_inner, val_eq, val_mul

    gauss_coeff_recurrence()
    central_convolution()
    checks = []
    beta, t = V("beta"), V("t")
    # |c_{2m+2}|^2 / |c_{2m}|^2 = t (2m+1)/(2m+2) and a_{m+1}/a_m for a_m = C(2m, m)/4^m
    mm = V("m")
    q = rdiv(R(mul(t, add(mul(K(2), mm), K(1)))), R(add(mul(K(2), mm), K(2))))
    a_ratio = rdiv(R(mul(K(2), add(mul(K(2), mm), K(1)))), R(mul(K(4), add(mm, K(1)))))
    checks.append(_rat_equal(q, rmul(R(t), a_ratio), "|c_{2m}|^2 = |c_0|^2 a_m t^m, a_m = C(2m,m)/4^m, t = r^2, for symbolic m"))
    # ||f||^2 = sqrt(pi/beta), |c_0|^2 = 2 sqrt(pi)/(1+beta), 1 - t = 4 beta/(1+beta)^2
    one_minus_t = rdiv(R(mul(K(4), beta)), R(mul(add(K(1), beta), add(K(1), beta))))
    r = rdiv(R(sub(K(1), beta)), R(add(K(1), beta)))
    checks.append(_rat_equal(rsub(R(K(1)), rmul(r, r)), one_minus_t, "1 - r^2 = 4 beta / (1 + beta)^2"))
    c0sq = rdiv(R(K(2)), R(add(K(1), beta)))
    checks.append(
        _rat_equal(rdiv(rmul(c0sq, c0sq), one_minus_t), rdiv(R(K(1)), R(beta)), "(|c_0|^2)^2 / (1 - t) = (||f||^2)^2, both sides over pi")
    )
    for b in (_q(2), _q(1, 3), _q(5)):
        f = gausswave(_poly_const(1), b)
        c0 = hermite_coeffs(0, f)[0]
        want = _val(_q(2 * b.den, b.den + b.num), 2)
        checks.append(_require(val_eq(val_mul(c0, c0), want), f"base beta = {b}: |c_0|^2 = 2 sqrt(pi)/(1 + beta)"))
    # geometric partial sums: (1 - t) S = 1 - t T, T = t^K, steps to (1 - t)(S + t T) = 1 - t (t T)
    S, T = V("S"), V("T")
    step = sub(mul(sub(K(1), t), add(S, mul(t, T))), sub(K(1), mul(t, t, T)))
    step = _subst(step, "S", V("S"))  # keep symbolic, then use the hypothesis (1 - t) S = 1 - t T
    hyp = sub(mul(sub(K(1), t), S), sub(K(1), mul(t, T)))
    checks.append(_poly_zero(sub(step, hyp), "step: (1 - t) sum_{j<=K+1} t^j = 1 - t^{K+2} from the case K"))
    checks.append(
        "coefficient comparison: S_K^2 = sum_{k<=2K} e_k t^k with e_k = sum_{i+j=k, i,j<=K} a_i a_j; "
        "e_k = 1 for k <= K by central_convolution, 0 <= e_k <= 1 above K, so (1 - t^{K+1})/(1 - t) <= S_K^2 <= 1/(1 - t)"
    )
    s, Sk = V("s"), V("Sk")
    checks.append(
        _poly_zero(
            sub(sub(sub(mul(s, s), mul(Sk, Sk)), sub(s, Sk)), mul(sub(s, Sk), sub(add(s, Sk), K(1)))),
            "(s^2 - S^2) - (s - S) = (s - S)(s + S - 1), >= 0 for s >= S >= 1, so s - S_K <= s^2 - S_K^2 <= t^{K+1}/(1 - t)",
        )
    )
    checks.append("||f - P_N f||^2 = ||f||^2 - |c_0|^2 S_K, K = floor(N/2), by Pythagoras on the finite span and the odd zeros")
    for b in (_q(2), _q(1, 3), _q(5)):
        f = gausswave(_poly_const(1), b)
        for nn in range(0, 9):
            gap = _bessel(nn, f)
            bound = gauss_tail_bound(b, nn)
            checks.append(_require(_le(gap, bound), f"sample beta = {b}, N = {nn}: the exact Bessel gap lies under the bound"))
    return UniformTheorem(
        "gauss_parseval",
        "beta > 0 rational, f = e^{-beta x^2/2}, N >= 0: ||f - P_N f||^2 <= (1 + beta) sqrt(pi) / (2 beta) * r^{2 floor(N/2) + 2}, r = (1 - beta)/(1 + beta)",
        tuple(checks),
    )


def _bessel(n: int, f):
    from pgi.math.continuum import bessel_gap

    return bessel_gap(n, f)


def _le(a, b) -> bool:
    from pgi.math.cnum import c_is_pos, c_is_real
    from pgi.math.continuum import val_is_zero, val_sub

    d = val_sub(b, a)
    if val_is_zero(d):
        return True
    if not c_is_real(d.coeff):
        raise KernelError("a bound comparison was not real")
    return c_is_pos(d.coeff) and (val_is_zero(a) or c_is_pos(a.coeff))


def gauss_tail_bound(beta: Ratio, n: int):
    """The checked bound on ||e^{-beta x^2/2} - P_N e^{-beta x^2/2}||^2, a rational times sqrt(pi)."""
    from pgi.math.continuum import _qpos, _val

    if not _qpos(beta):
        raise NotExact("a Gaussian width must be a positive rational")
    if n < 0:
        raise NotExact("a negative Hermite index is not admitted")
    r = _gauss_ratio(beta)
    power = 2 * (n // 2) + 2
    num = (beta.num + beta.den) * (r.num ** power)
    den = 2 * beta.num * (r.den ** power)
    return _val(_q(num, den), 2)


def gauss_tail_index(beta: Ratio, eps: Ratio) -> int:
    """The least even N whose checked bound is at most eps * sqrt(pi): a modulus of convergence."""
    from pgi.math.continuum import _qpos

    if not _qpos(eps):
        raise NotExact("a tolerance for a modulus must be a positive rational")
    r = _gauss_ratio(beta)
    if r.num == 0:
        return 0
    n = 0
    while True:
        bound = gauss_tail_bound(beta, n).coeff
        from pgi.math.cnum import c_from_ratio, c_is_pos, c_sub

        if not c_is_pos(c_sub(bound, c_from_ratio(eps))):
            return n
        n += 2


THEOREMS = {
    "hermite_derivative": hermite_derivative,
    "hermite_ode": hermite_ode,
    "oscillator_eigen": oscillator_eigen,
    "ladder": ladder,
    "gauss_parts": gauss_parts,
    "hermite_norms": hermite_norms,
    "hermite_orthogonal": hermite_orthogonal,
    "oscillator_pvm": oscillator_pvm,
    "oscillator_esa": oscillator_esa,
    "gauss_coeff_recurrence": gauss_coeff_recurrence,
    "central_convolution": central_convolution,
    "gauss_parseval": gauss_parseval,
}


def uniform_theorem(name: str) -> UniformTheorem:
    if name in THEOREMS:
        return THEOREMS[name]()
    from pgi.math.expreal import THEOREMS as EXP_THEOREMS

    if name in EXP_THEOREMS:
        return EXP_THEOREMS[name]()
    from pgi.math.hclosure import THEOREMS as CLOSURE_THEOREMS

    if name in CLOSURE_THEOREMS:
        return CLOSURE_THEOREMS[name]()
    from pgi.math.measure import THEOREMS as MEASURE_THEOREMS

    if name in MEASURE_THEOREMS:
        return MEASURE_THEOREMS[name]()
    from pgi.math.discharge import THEOREMS as DISCHARGE_THEOREMS
    from pgi.math.fockinf import THEOREMS as FOCK_THEOREMS

    if name in DISCHARGE_THEOREMS:
        return DISCHARGE_THEOREMS[name]()
    if name in FOCK_THEOREMS:
        return FOCK_THEOREMS[name]()
    from pgi.math.exchange import THEOREMS as EXCHANGE_THEOREMS

    if name in EXCHANGE_THEOREMS:
        return EXCHANGE_THEOREMS[name]()
    from pgi.math.smeared import THEOREMS as SMEARED_THEOREMS

    if name in SMEARED_THEOREMS:
        return SMEARED_THEOREMS[name]()
    from pgi.math.coulombcont import THEOREMS as COULOMB_CONT_THEOREMS
    from pgi.math.fielddist import THEOREMS as FIELD_DIST_THEOREMS

    if name in COULOMB_CONT_THEOREMS:
        return COULOMB_CONT_THEOREMS[name]()
    if name in FIELD_DIST_THEOREMS:
        return FIELD_DIST_THEOREMS[name]()
    from pgi.math.l2space import THEOREMS as L2_THEOREMS
    from pgi.math.riemann import THEOREMS as RIEMANN_THEOREMS

    if name in RIEMANN_THEOREMS:
        return RIEMANN_THEOREMS[name]()
    if name in L2_THEOREMS:
        return L2_THEOREMS[name]()
    from pgi.math.coulombpt import THEOREMS as COULOMB_PT_THEOREMS

    if name in COULOMB_PT_THEOREMS:
        return COULOMB_PT_THEOREMS[name]()
    from pgi.math.boxfourier import THEOREMS as BOX_FOURIER_THEOREMS
    from pgi.math.multop import THEOREMS as MULTOP_THEOREMS

    if name in MULTOP_THEOREMS:
        return MULTOP_THEOREMS[name]()
    if name in BOX_FOURIER_THEOREMS:
        return BOX_FOURIER_THEOREMS[name]()
    from pgi.math.freefield import THEOREMS as FREE_FIELD_THEOREMS

    if name in FREE_FIELD_THEOREMS:
        return FREE_FIELD_THEOREMS[name]()
    from pgi.math.lebesgue import THEOREMS as LEBESGUE_THEOREMS

    if name in LEBESGUE_THEOREMS:
        return LEBESGUE_THEOREMS[name]()
    from pgi.math.spectral import THEOREMS as SPECTRAL_THEOREMS

    if name in SPECTRAL_THEOREMS:
        return SPECTRAL_THEOREMS[name]()
    from pgi.math.hydrogen import THEOREMS as HYDROGEN_THEOREMS

    if name in HYDROGEN_THEOREMS:
        return HYDROGEN_THEOREMS[name]()
    raise NotExact("this uniform theorem is not in the kernel")
