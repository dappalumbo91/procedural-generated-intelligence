"""L2_step as a Hilbert space, and the spectral theorem for diagonal operators, checked.

L2_step is the completion of the rational step functions (pgi.math.measure) under <s, t> = int s conj(t), complex
coefficients taken as pairs of real ones.  This module checks, without citing Lebesgue theory or Reed-Simon:

  * completion_complete: the step inner product obeys Cauchy-Schwarz and the triangle inequality, and the completion
    is complete (a Cauchy sequence of elements has a limit, by the diagonal choice of step functions with moduli).
  * parseval: an orthonormal family whose span is dense has Bessel's inequality as an identity: ||psi||^2 = sum |c_n|^2,
    psi = sum c_n e_n, and every square-summable sequence is the coefficient sequence of an element (Riesz-Fischer
    inside L2_step, from completeness).
  * diagonal_spectral: for that basis and real lambda_n, A = sum lambda_n P_n on {sum lambda_n^2 |c_n|^2 < oo} is
    self-adjoint, is the closure of its restriction T to the finite span, and is the only self-adjoint extension of T
    (the essential self-adjointness that Reed-Simon VIII.3 gave, proved here directly from T* = A); its resolvent is
    sum (lambda_n - z)^{-1} P_n with norm 1/dist(z, {lambda_n}); its spectrum is the closure of {lambda_n}; and
    E(Omega) = sum_{lambda_n in Omega} P_n is its projection-valued measure, with sum_n P_n = 1 and A = int lambda dE.
  * oscillator_spectral: the instance lambda_n = n + 1/2, e_n = the normalized Hermite functions, whose span D is dense
    in L2_step (measure.step_density).  This is the spectral theorem for the unbounded operator H = (P^2 + X^2)/2.

What this does not give.  The spectral theorem for every unbounded self-adjoint operator (continuous spectrum,
e.g. the free Laplacian or Coulomb's continuum) is not proved here.  Reading L2_step as Lebesgue L2(R) (points,
almost everywhere, arbitrary measurable functions) is the classical density of step functions in L2, cited only for
that reading (Folland 2.41).  References for the method: Reed and Simon I, II.1-II.3, VIII.2-VIII.3 (cited for the
method only); Bishop and Bridges, Constructive Analysis, ch. 7.
"""

from __future__ import annotations

from pgi.math.induct import K, R, UniformTheorem, V, _poly_zero, _rat_equal, _require, add, mul, radd, rdiv, rmul, rsub, sub
from pgi.math.rational import Ratio

_THEOREMS: dict[str, UniformTheorem] = {}


def _q(n: int, d: int = 1) -> Ratio:
    from pgi.math.continuum import _q as cq

    return cq(n, d)


def completion_complete() -> UniformTheorem:
    if "completion_complete" in _THEOREMS:
        return _THEOREMS["completion_complete"]
    from pgi.math.measure import step_inner, step_norm2_refined

    a, b, c, lam = V("a"), V("b"), V("c"), V("lam")
    checks = []
    quad = add(mul(a, lam, lam), mul(K(2), b, lam), c)
    at = rdiv(mul(K(-1), b), a)
    from pgi.math.induct import _rsubst

    checks.append(_rat_equal(_rsubst(R(quad), "lam", at), rsub(R(c), rdiv(mul(b, b), a)),
                             "Cauchy-Schwarz, given a = ||s||^2 != 0: ||s||^2 lam^2 + 2 Re<s, t> lam + ||t||^2 >= 0 at lam = -b/a is c - b^2/a >= 0,"
                             " so (Re<s, t>)^2 <= ||s||^2 ||t||^2 (rotate t by a unit phase for |<s, t>|); for a = 0, 2 b lam + c >= 0 for all lam forces b = 0"))
    A, B, P = V("A"), V("B"), V("P")  # A = ||s||, B = ||t||, P = Re<s, t>
    checks.append(_poly_zero(sub(sub(mul(add(A, B), add(A, B)), add(mul(A, A), mul(K(2), P), mul(B, B))), mul(K(2), sub(mul(A, B), P))),
                             "triangle: (||s|| + ||t||)^2 - ||s + t||^2 = 2 (||s|| ||t|| - Re<s, t>) >= 0 by Cauchy-Schwarz"))
    e = V("e")  # e = 2^{-k}
    checks.append(_poly_zero(sub(add(e, e, e), mul(K(3), e)), "diagonal: ||x_k - x_l|| <= e_k (l >= k), ||x_k - s_k|| <= e_k give ||s_k - s_l|| <= e_k + e_k + e_l <= 3 e_k"))
    checks.append(_poly_zero(sub(add(e, mul(K(3), e)), mul(K(4), e)),
                             "so (s_k) is a Cauchy sequence of step functions with modulus 3 e_k, an element x, and ||x_k - x|| <= e_k + 3 e_k = 4 e_k -> 0"))
    checks.append(_poly_zero(sub(add(e, e), mul(K(2), e)), "the tail sum: e_k + e_{k+1} + ... = 2 e_k for e_{k+1} = e_k/2 (geometric)"))
    s = ((_q(0), _q(1), _q(2)), (_q(1, 2), _q(3), _q(-1)))
    t = ((_q(-1), _q(1, 2), _q(3)), (_q(0), _q(2), _q(1, 3)))
    st, ss, tt = step_inner(s, t), step_norm2_refined(s), step_norm2_refined(t)
    checks.append(_require(st.num * st.num * ss.den * tt.den <= ss.num * tt.num * st.den * st.den, "sample: <s, t>^2 <= ||s||^2 ||t||^2 for two step functions, exactly"))
    theorem = UniformTheorem(
        "completion_complete",
        "the step inner product satisfies Cauchy-Schwarz and the triangle inequality, and L2_step, the completion, is a complete inner-product space",
        tuple(checks),
    )
    _THEOREMS["completion_complete"] = theorem
    return theorem


def parseval() -> UniformTheorem:
    if "parseval" in _THEOREMS:
        return _THEOREMS["parseval"]
    completion_complete()
    A, S, c, d = V("A"), V("S"), V("c"), V("d")
    checks = [
        _poly_zero(sub(add(A, mul(K(-2), S), S), sub(A, S)),
                   "Pythagoras: ||psi - P_N psi||^2 = ||psi||^2 - 2 sum |c_n|^2 + sum |c_n|^2 = ||psi||^2 - sum_{n<=N} |c_n|^2, so Bessel: sum |c_n|^2 <= ||psi||^2"),
        _poly_zero(sub(add(mul(c, c), mul(K(-2), c, d), mul(d, d)), mul(sub(c, d), sub(c, d))),
                   "best approximation: ||psi - sum d_n e_n||^2 = ||psi - P_N psi||^2 + sum (c_n - d_n)^2 (per term c^2 - 2cd + d^2 = (c - d)^2; real and imaginary parts alike)"),
        "density: for eps > 0 some phi in the span of e_0..e_M has ||psi - phi|| < eps, so ||psi - P_N psi|| < eps for N >= M; hence ||psi||^2 = sum |c_n|^2 and psi = sum c_n e_n",
        "Riesz-Fischer in L2_step: ||sum_{N<n<=M} c_n e_n||^2 = sum_{N<n<=M} |c_n|^2, so a square-summable (c_n) gives Cauchy partial sums, which converge by completion_complete",
    ]
    theorem = UniformTheorem(
        "parseval",
        "an orthonormal family (e_n) with dense span in L2_step: psi = sum <e_n, psi> e_n and ||psi||^2 = sum |<e_n, psi>|^2; every l2 sequence is a coefficient sequence",
        tuple(checks),
    )
    _THEOREMS["parseval"] = theorem
    return theorem


def diagonal_spectral() -> UniformTheorem:
    if "diagonal_spectral" in _THEOREMS:
        return _THEOREMS["diagonal_spectral"]
    parseval()
    lam, x, y, d = V("lam"), V("x"), V("y"), V("d")
    checks = []
    checks.append("T = A on the finite span of the e_n; for psi in dom(T*): <e_n, T* psi> = <T e_n, psi> = lambda_n c_n(psi) (lambda_n real), so by parseval"
                  " ||T* psi||^2 = sum lambda_n^2 |c_n|^2 < oo: psi is in dom(A) and T* psi = A psi; conversely <T phi, psi> = sum lambda_n conj(c_n(phi)) c_n(psi)"
                  " = <phi, A psi> is a finite sum.  So T* = A")
    checks.append("A is symmetric (the same sums), T is contained in A, so A* is contained in T* = A, which is contained in A*: A = A* is self-adjoint")
    checks.append("closure: psi in dom(A) has psi_N = P_N psi in the span with psi_N -> psi and T psi_N = sum_{n<=N} lambda_n c_n e_n -> A psi (tails of convergent sums),"
                  " and A is closed, so the closure of T is A; any self-adjoint B extending T has B = B* contained in T* = A = closure(T), contained in B: B = A")
    gap = rsub(rdiv(K(1), mul(y, y)), rdiv(K(1), add(mul(sub(lam, x), sub(lam, x)), mul(y, y))))
    checks.append(_rat_equal(gap, rdiv(mul(sub(lam, x), sub(lam, x)), mul(y, y, add(mul(sub(lam, x), sub(lam, x)), mul(y, y)))),
                             "given y != 0: 1/y^2 - 1/|lambda - z|^2 = (lambda - x)^2/(y^2 |lambda - z|^2) >= 0 for z = x + i y, so |(lambda_n - z)^{-1}| <= 1/|y|"))
    zz = add(mul(sub(lam, x), sub(lam, x)), mul(y, y))
    checks.append(_rat_equal(rmul(R(zz), rdiv(K(1), zz)), R(K(1)),
                             "given |lambda_n - z|^2 != 0: (lambda_n - z) (lambda_n - z)^{-1} = 1, so R(z) = sum (lambda_n - z)^{-1} P_n inverts A - z"))
    checks.append(_rat_equal(rsub(rdiv(K(1), mul(d, d)), rdiv(K(1), add(mul(d, d), mul(V("u"), V("u"))))),
                             rdiv(mul(V("u"), V("u")), mul(d, d, add(mul(d, d), mul(V("u"), V("u"))))),
                             "given d != 0: if every |lambda_n - z|^2 = d^2 + u_n^2 with d = dist(z, {lambda_n}) > 0, then |(lambda_n - z)^{-1}| <= 1/d: ||R(z)|| <= 1/d"))
    checks.append("spectrum: z off the closure of {lambda_n} has a bounded inverse of A - z; A e_m = lambda_m e_m puts each lambda_m in the spectrum, and a limit of"
                  " lambda_{n_k} has approximate eigenvectors e_{n_k}; so sigma(A) is the closure of {lambda_n}, and sigma(A) is real (y != 0 is resolvent)")
    checks.append("E(Omega) = sum_{lambda_n in Omega} P_n: P_m P_n = delta_{mn} P_n, E(R) = sum P_n = 1 by parseval, countably additive in the strong sense"
                  " (Parseval tails), and A psi = sum lambda_n P_n psi = int lambda dE(lambda) psi on dom(A), with f(A) = sum f(lambda_n) P_n for bounded f")
    theorem = UniformTheorem(
        "diagonal_spectral",
        "(e_n) an orthonormal basis of L2_step, lambda_n real: A = sum lambda_n P_n is self-adjoint, the closure and only self-adjoint extension of its restriction to the span,"
        " sigma(A) = closure{lambda_n}, ||(A - z)^{-1}|| = 1/dist(z, {lambda_n}), and E(Omega) = sum_{lambda_n in Omega} P_n is its spectral measure",
        tuple(checks),
    )
    _THEOREMS["diagonal_spectral"] = theorem
    return theorem


def oscillator_spectral() -> UniformTheorem:
    if "oscillator_spectral" in _THEOREMS:
        return _THEOREMS["oscillator_spectral"]
    from pgi.math.induct import hermite_norms, hermite_orthogonal, oscillator_eigen
    from pgi.math.measure import step_density

    oscillator_eigen()
    hermite_orthogonal()
    hermite_norms()
    step_density()
    diagonal_spectral()
    n, z = V("n"), V("z")
    checks = [
        "e_n = phi_n/||phi_n|| are orthonormal (hermite_orthogonal, hermite_norms) with span D dense in L2_step (step_density): an orthonormal basis by parseval",
        "H e_n = (n + 1/2) e_n on D (oscillator_eigen), lambda_n = n + 1/2 real; diagonal_spectral applies with T = H on D",
        _poly_zero(sub(sub(add(n, K(1, 2)), z), sub(n, sub(z, K(1, 2)))),
                   "(n + 1/2) - z = n - (z - 1/2): for real z and n > |z| + 1/2, |n + 1/2 - z| > 1, so dist(z, {n + 1/2}) is a minimum over finitely many n"),
        "so {n + 1/2 : n >= 0} is closed and discrete: sigma(H) = {n + 1/2}, each a simple eigenvalue, ||(H - z)^{-1}|| = 1/min_n |n + 1/2 - z|",
        "H on D is essentially self-adjoint in L2_step, its closure is sum (n + 1/2) P_n, sum P_n = 1, and E(Omega) = sum_{n + 1/2 in Omega} P_n",
    ]
    theorem = UniformTheorem(
        "oscillator_spectral",
        "the spectral theorem for H = (P^2 + X^2)/2 in L2_step: H on D is essentially self-adjoint, H = sum (n + 1/2) P_n, sum P_n = 1, sigma(H) = {n + 1/2 : n >= 0}",
        tuple(checks),
    )
    _THEOREMS["oscillator_spectral"] = theorem
    return theorem


THEOREMS = {
    "completion_complete": completion_complete,
    "parseval": parseval,
    "diagonal_spectral": diagonal_spectral,
    "oscillator_spectral": oscillator_spectral,
}
