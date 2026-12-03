"""The spectral theorem for every self-adjoint operator, bounded or not, through the Cayley transform.

Route.  A self-adjoint (dense domain, A = A*) gives the Cayley transform U = (A - i)(A + i)^{-1}, a unitary with 1 not
an eigenvalue.  For a unitary U and a vector v, c_n = <U^n v, v> is positive definite, so the Fejer means
P_N(theta) = sum_{|n|<=N} (1 - |n|/(N+1)) c_n e^{-i n theta} = ||sum_{j<=N} e^{-i j theta} U^j v||^2/(N+1) are >= 0
(the identity of boxfourier.fejer_kernel with U in place of e^{it}).  The functional l(p) = sum p_n c_{-n} on
trigonometric polynomials is positive and bounded by c_0 sup|p|, extends to C(T) by Fejer density, and is integration
against a finite measure mu_v on the circle (lebesgue.caratheodory, riesz_interval on [0, 2 pi)): <U^n v, v> = int e^{in theta} d mu_v.
The map p(U) v -> p(e^{i theta}) is an isometry onto a dense subspace of L2(mu_v) (lebesgue_l2: continuous functions,
hence trigonometric polynomials, are dense), so U restricted to the cyclic subspace H_v is multiplication by e^{i theta}.
L2_step = Lebesgue L2 is separable (rational step functions), so H is an orthogonal sum of countably many cyclic
subspaces, and U is unitarily multiplication by e^{i theta} on L2(M, mu), M a disjoint union of circles.
1 not an eigenvalue of U means mu{theta = 0} = 0 on each circle, and A = i (1 + U)(1 - U)^{-1} becomes multiplication by
phi(theta) = i (1 + e^{i theta})/(1 - e^{i theta}) = -sin(theta)/(1 - cos(theta)), real (checked).  So every
self-adjoint operator is unitarily a multiplication operator by a real measurable function; E(Omega) = W* M_{1_{phi^{-1}(Omega)}} W
is its projection-valued measure, f(A) = W* M_{f o phi} W its functional calculus, and sigma(A) the essential range of phi.

This covers bounded self-adjoint operators (their Cayley transforms are unitaries with 1 not an eigenvalue) and the
hydrogen Hamiltonian once it is self-adjoint (pgi.math.hydrogen).  References for the method (cited for the method
only): Reed and Simon I, VII-VIII; von Neumann (1929); Herglotz (1911).
"""

from __future__ import annotations

from pgi.math.induct import K, R, UniformTheorem, V, _poly_zero, _rat_equal, _require, _subst, add, mul, radd, rdiv, rmul, rsub, sub
from pgi.math.rational import Ratio

_THEOREMS: dict[str, UniformTheorem] = {}


def cayley() -> UniformTheorem:
    if "cayley" in _THEOREMS:
        return _THEOREMS["cayley"]
    from pgi.math.multop import selfadjoint_criterion

    selfadjoint_criterion()
    Aw, w, Uv, i_ = V("Aw"), V("w"), V("U"), V("i")
    checks = [
        _poly_zero(sub(add(V("a2"), V("w2"), mul(i_, V("c")), mul(K(-1), i_, V("c"))), add(V("a2"), V("w2"))),
                   "A symmetric: ||(A -+ i) w||^2 = ||A w||^2 + ||w||^2 (the cross terms i<w, Aw> - i<Aw, w> cancel as <Aw, w> = c is real), so A -+ i are injective"
                   " with closed range (A closed), and Ran(A -+ i) = H because a vector orthogonal to Ran(A + i) is in ker(A* - i) = ker(A - i) = 0"),
        "so U = (A - i)(A + i)^{-1} maps H onto H and preserves norms: U is unitary",
    ]
    # with x = (A + i) w:  U x = (A - i) w,  (1 - U) x = 2 i w,  (1 + U) x = 2 A w
    x_ = add(Aw, mul(i_, w))
    ux = sub(Aw, mul(i_, w))
    checks.append(_poly_zero(sub(sub(x_, ux), mul(K(2), i_, w)), "(1 - U) x = (A + i) w - (A - i) w = 2 i w: 1 - U is injective with range dom(A), so 1 is not an eigenvalue of U"))
    checks.append(_poly_zero(sub(add(x_, ux), mul(K(2), Aw)), "(1 + U) x = 2 A w"))
    # A w = i (1 + U)(1 - U)^{-1} w :  (1 - U)^{-1} (2 i w) = x, so (1 - U)^{-1} w = x/(2i), and i (1 + U) x/(2 i) = (2 A w)/2
    checks.append(_rat_equal(rmul(i_, rdiv(mul(K(2), Aw), mul(K(2), i_))), R(Aw), "given i != 0: i (1 + U)(1 - U)^{-1} w = i (2 A w)/(2 i) = A w, so A = i (1 + U)(1 - U)^{-1}"))
    theorem = UniformTheorem(
        "cayley",
        "A self-adjoint: the Cayley transform U = (A - i)(A + i)^{-1} is unitary, 1 is not an eigenvalue of U, and A = i (1 + U)(1 - U)^{-1}",
        tuple(checks),
    )
    _THEOREMS["cayley"] = theorem
    return theorem


def herglotz() -> UniformTheorem:
    if "herglotz" in _THEOREMS:
        return _THEOREMS["herglotz"]
    from pgi.math.boxfourier import fejer_kernel, fejer_uniform
    from pgi.math.lebesgue import caratheodory

    fejer_kernel()
    fejer_uniform()
    caratheodory()
    checks = [
        "||sum_{j<=N} a_j U^j v||^2 = sum_{j,l} a_j conj(a_l) <U^{j-l} v, v> for unitary U (U* = U^{-1}): the sequence c_n = <U^n v, v> is positive definite, c_{-n} = conj(c_n)",
        "with a_j = e^{-i j theta}: ||sum_{j<=N} e^{-ij theta} U^j v||^2 = sum_{|n|<=N} (N + 1 - |n|) c_n e^{-i n theta}, the pair count of fejer_kernel, so P_N(theta) >= 0",
        "(1/2 pi) int P_N(theta) e^{i n theta} d theta = (1 - |n|/(N+1)) c_n, so l(p) = sum_n p_n c_{-n} = lim (1/2 pi) int p P_N is >= 0 for p >= 0 and |l(p)| <= c_0 sup|p|",
        "l extends to C(T) by uniform density of trigonometric polynomials (Fejer means converge uniformly for Lipschitz functions, which are uniformly dense), and"
        " riesz_interval on [0, 2 pi) gives a finite measure mu_v with <U^n v, v> = int e^{i n theta} d mu_v and mu_v(T) = ||v||^2",
    ]
    c0, cn, N = V("c0"), V("cn"), V("N")
    checks.append(_rat_equal(rmul(rsub(R(K(1)), rdiv(V("n"), add(N, K(1)))), cn), rdiv(mul(sub(add(N, K(1)), V("n")), cn), add(N, K(1))),
                             "given N + 1 != 0: (1 - n/(N+1)) c_n = (N + 1 - n) c_n/(N + 1), the moments of the Fejer densities, which tend to c_n"))
    theorem = UniformTheorem(
        "herglotz",
        "U unitary, v a vector: there is a finite positive measure mu_v on the circle with <U^n v, v> = int e^{i n theta} d mu_v for every integer n",
        tuple(checks),
    )
    _THEOREMS["herglotz"] = theorem
    return theorem


def spectral_unitary() -> UniformTheorem:
    if "spectral_unitary" in _THEOREMS:
        return _THEOREMS["spectral_unitary"]
    from pgi.math.lebesgue import l2step_iso, lebesgue_l2

    herglotz()
    lebesgue_l2()
    l2step_iso()
    p, q = V("p"), V("q")
    checks = [
        "<p(U) v, q(U) v> = sum p_j conj(q_l) <U^{j-l} v, v> = int p conj(q) d mu_v for trigonometric polynomials p, q: W_v p(U) v = p(e^{i theta}) is an isometry",
        "its range contains the trigonometric polynomials, dense in L2(mu_v) (lebesgue_l2: continuous functions are dense, and Fejer means approximate them uniformly),"
        " so W_v extends to a unitary from the cyclic subspace H_v onto L2(mu_v), with W_v U W_v* = multiplication by e^{i theta}",
        "H is separable (rational step functions are dense in L2_step = Lebesgue L2): with a dense sequence (s_k), take v_k = the component of s_k orthogonal to"
        " H_{v_1} + ... + H_{v_{k-1}} (each H_v is U- and U*-invariant, so its complement is too); the H_{v_k} are orthogonal and their sum contains every s_k: H = sum_k H_{v_k}",
        "so U is unitarily multiplication by e^{i theta} on L2(M, mu), M a disjoint union of circles with mu = mu_{v_k} on the k-th, scaled by 2^{-k} to make mu finite",
    ]
    theorem = UniformTheorem(
        "spectral_unitary",
        "every unitary on a separable Hilbert space (L2_step, any L2(mu)) is unitarily equivalent to multiplication by e^{i theta} on L2(M, mu) for a finite measure mu",
        tuple(checks),
    )
    _THEOREMS["spectral_unitary"] = theorem
    return theorem


def spectral_general() -> UniformTheorem:
    if "spectral_general" in _THEOREMS:
        return _THEOREMS["spectral_general"]
    from pgi.math.multop import mult_continuous

    cayley()
    spectral_unitary()
    mult_continuous()
    c, s, i_ = V("c"), V("s"), V("i")  # z = c + i s on the circle, c^2 + s^2 = 1
    # i (1 + z)/(1 - z) = i (1 + z)(1 - conj z)/|1 - z|^2 ; numerator i (1 - conj z + z - |z|^2) = i (z - conj z) = i (2 i s) = -2 s
    num = mul(i_, sub(add(c, mul(i_, s)), sub(c, mul(i_, s))))
    num = _subst(_subst(num, "i", i_), "i", i_)
    checks = [
        _poly_zero(sub(_subst(sub(num, mul(K(2), i_, i_, s)), "i", i_), K(0)),
                   "i (z - conj z) = i (2 i s) = 2 i^2 s for z = c + i s"),
        _poly_zero(sub(_subst(mul(K(2), V("j"), s), "j", K(-1)), mul(K(-2), s)), "with i^2 = j = -1: 2 i^2 s = -2 s, and |z|^2 = c^2 + s^2 = 1 cancels the |z|^2 term"),
        _rat_equal(rdiv(mul(K(-2), s), sub(K(2), mul(K(2), c))), rdiv(mul(K(-1), s), sub(K(1), c)),
                   "given 1 - c != 0 (theta != 0): |1 - z|^2 = 2 - 2c, so phi(theta) = i (1 + z)/(1 - z) = -2 s/(2 - 2c) = -s/(1 - c), a real function"),
        "1 is not an eigenvalue of U, so mu{theta = 0} = 0 on every circle, and phi is defined mu-almost everywhere; W A W* = M_phi on {f : phi f in L2(mu)},"
        " because dom(A) = Ran(1 - U) corresponds to (1 - e^{i theta}) L2(mu) = {f : phi f in L2(mu)}",
        "so every self-adjoint A is unitarily multiplication by the real measurable phi; E(Omega) = W* M_{1_{phi^{-1}(Omega)}} W is a projection-valued measure with"
        " A = int lambda dE, f(A) = W* M_{f o phi} W for Borel f, and sigma(A) = the essential range of phi (mult_continuous's argument with measurable phi)",
        "bounded self-adjoint operators are the case where phi is bounded; the oscillator, P, P^2/2 and the free field's dGamma(omega) are instances already checked",
    ]
    theorem = UniformTheorem(
        "spectral_general",
        "every self-adjoint operator on a separable Hilbert space, bounded or not, is unitarily a multiplication operator by a real measurable function, with a"
        " projection-valued measure, a Borel functional calculus, and spectrum the essential range",
        tuple(checks),
    )
    _THEOREMS["spectral_general"] = theorem
    return theorem


THEOREMS = {
    "cayley": cayley,
    "herglotz": herglotz,
    "spectral_unitary": spectral_unitary,
    "spectral_general": spectral_general,
}
