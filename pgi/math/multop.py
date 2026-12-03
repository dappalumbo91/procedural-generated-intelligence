"""The spectral theorem in multiplication-operator form, in L2_step: real step and continuous multipliers, the
Fourier transform as a unitary of L2_step, the momentum P and the free Hamiltonian P^2/2.

Step multipliers.  For a real rational step function s, M_s maps step functions to step functions exactly (step_mul,
on the common refinement), is symmetric (<M_s t, u> = <t, M_s u>, an exact identity cell by cell) and bounded with
||M_s|| = max |a_i| (refined sums), so it extends to all of L2_step.  Its spectral measure is
E(Omega) = M_{1_{s^{-1}(Omega)}}: a finite sum of indicator multipliers, P_a P_b = delta_{ab} P_a, sum P_a = 1.

Continuous multipliers.  For a real phi, Lipschitz on each compact interval (polynomials, the dispersion
omega(k) = sqrt(k^2 + m^2), the Coulomb-free kinetic k^2/2), M_phi on {psi : phi psi in L2_step} is defined through the
bounded truncations phi 1_[-n, n] (a Lipschitz function times a step function is a limit of step functions with the
modulus of pgi.math.riemann).  M_phi is symmetric and M_phi -+ i have the bounded inverses M_{1/(phi -+ i)}, norm at
most 1 (given phi real, |phi - z|^2 = (phi - x)^2 + y^2 >= y^2 with y != 0); a symmetric T with Ran(T -+ i) = H is
self-adjoint (proved here: (T* - i) psi = (T - i) phi gives psi - phi orthogonal to Ran(T + i) = H).  The spectrum is
the closure of the range of phi (normalized indicators of short intervals where |phi - lambda| <= eps are Weyl
vectors; off the closed range 1/(phi - lambda) is bounded), and E(I) = M_{1_{phi^{-1}(I)}}.  lambda is an eigenvalue
only when phi^{-1}(lambda) has positive length, so a nonconstant polynomial has no eigenvalues: its spectral measures
<psi, E(I) psi> = int_{phi^{-1}(I)} |psi|^2 have no atoms.

Fourier transform.  On the Hermite span the integral transform satisfies F(x f) = i (F f)' and F(f') = i k F f
(gauss_parts boundary terms vanish), so F a^dagger = -i a^dagger F (checked), and F phi_0 = phi_0 (gauss_fourier,
with ||phi_0||^2 = sqrt(pi)); by induction F phi_n = (-i)^n phi_n.  So F is diagonal in the Hermite basis with
unimodular eigenvalues: a unitary of L2_step (diagonal_spectral), F^4 = 1, Parseval.  The momentum P = F^{-1} M_k F
is self-adjoint, agrees with -i d/dx on the Hermite span, has sigma(P) = R and E_P(I) = F^{-1} M_{1_I} F; the free
Hamiltonian P^2/2 = F^{-1} M_{k^2/2} F has sigma = [0, oo) and no eigenvalues.

Not given: the general spectral theorem for every self-adjoint operator (that every one is unitarily a multiplication
operator), and Coulomb's continuous spectrum beyond coulombcont and coulombpt.  References for the method (cited for
the method only): Reed and Simon I, VIII.3 and IX.1; Teschl, Mathematical Methods in Quantum Mechanics, ch. 3 and 7.
"""

from __future__ import annotations

from functools import cmp_to_key

from pgi.math.expreal import _qabs, _qadd, _qle, _qmul, _qsub
from pgi.math.induct import K, R, UniformTheorem, V, _derive, _poly_zero, _rat_equal, _require, add, mul, radd, rdiv, rmul, rsub, sub
from pgi.math.kernel import NotExact
from pgi.math.rational import Ratio

_THEOREMS: dict[str, UniformTheorem] = {}


def _q(n: int, d: int = 1) -> Ratio:
    from pgi.math.continuum import _q as cq

    return cq(n, d)


def _cells(*steps):
    from pgi.math.measure import _check_step

    pts = sorted({p for s in steps for c, d, _a in _check_step(s) for p in (c, d)}, key=cmp_to_key(lambda a, b: a.num * b.den - b.num * a.den))
    return list(zip(pts, pts[1:]))


def _value(step, lo, hi) -> Ratio:
    v = _q(0)
    for c, d, a in step:
        if _qle(c, lo) and _qle(hi, d):
            v = _qadd(v, a)
    return v


def step_mul(s, t):
    """The pointwise product of two rational step functions, as a step function on the common refinement."""
    out = []
    for lo, hi in _cells(s, t):
        v = _qmul(_value(s, lo, hi), _value(t, lo, hi))
        if v.num != 0:
            out.append((lo, hi, v))
    return tuple(out)


def step_sup(s) -> Ratio:
    """max |s| over the refined cells (0 for the zero function)."""
    best = _q(0)
    for lo, hi in _cells(s):
        a = _qabs(_value(s, lo, hi))
        if _qle(best, a):
            best = a
    return best


def step_preimage(s, lo: Ratio, hi: Ratio):
    """The indicator of {x : lo <= s(x) <= hi}, restricted to the support cells of s, as a step function."""
    if not _qle(lo, hi):
        raise NotExact("an interval needs lo <= hi")
    out = []
    for c, d in _cells(s):
        v = _value(s, c, d)
        if _qle(lo, v) and _qle(v, hi):
            out.append((c, d, _q(1)))
    return tuple(out)


def mult_step() -> UniformTheorem:
    if "mult_step" in _THEOREMS:
        return _THEOREMS["mult_step"]
    from pgi.math.l2space import completion_complete
    from pgi.math.measure import step_inner, step_norm2_refined

    completion_complete()
    a, t, u, m, w = V("a"), V("t"), V("u"), V("M"), V("w")
    checks = [
        _poly_zero(sub(mul(a, t, u, w), mul(t, a, u, w)), "cell by cell: (a t) u |cell| = t (a u) |cell|, so <M_s t, u> = <t, M_s u> for real s"),
        _poly_zero(sub(sub(mul(m, m, t, t, w), mul(a, a, t, t, w)), mul(sub(mul(m, m), mul(a, a)), t, t, w)),
                   "(M^2 - a^2) t^2 |cell| >= 0 for |a| <= M: ||M_s t||^2 <= (max|a_i|)^2 ||t||^2, so M_s extends to L2_step by continuity"),
        "indicators are idempotent and real, so E(Omega) = M_{1_{s^{-1}(Omega)}} are orthogonal projections (sampled exactly below)",
        "E over the distinct values a of s: P_a P_b = delta_{ab} P_a, sum_a P_a = M_{1_supp} + M_{1_{s = 0}} = 1, and M_s = sum_a a P_a; sigma(M_s) is the set of values (0 included off the support)",
    ]
    s = ((_q(0), _q(1), _q(2)), (_q(1, 2), _q(3), _q(-1)))
    t1 = ((_q(-1), _q(1, 2), _q(3)), (_q(1, 4), _q(2), _q(1, 3)))
    t2 = ((_q(0), _q(5, 2), _q(-2)),)
    checks.append(_require(step_inner(step_mul(s, t1), t2) == step_inner(t1, step_mul(s, t2)), "sample: <M_s t1, t2> = <t1, M_s t2> exactly"))
    sup = step_sup(s)
    lhs = step_norm2_refined(step_mul(s, t1))
    rhs = _qmul(_qmul(sup, sup), step_norm2_refined(t1))
    checks.append(_require(_qle(lhs, rhs), f"sample: ||M_s t||^2 <= {sup.num}/{sup.den}^2 ||t||^2 exactly"))
    e = step_preimage(s, _q(1), _q(2))
    checks.append(_require(step_mul(e, e) == e and step_mul(e, step_preimage(s, _q(-1), _q(-1))) == (), "sample: the spectral projections of s are idempotent and orthogonal"))
    theorem = UniformTheorem(
        "mult_step",
        "s a real rational step function: M_s is bounded self-adjoint on L2_step, ||M_s|| = max|s|, M_s = sum_a a P_a with P_a = M_{1_{s = a}}, sigma(M_s) = the values of s",
        tuple(checks),
    )
    _THEOREMS["mult_step"] = theorem
    return theorem


def selfadjoint_criterion() -> UniformTheorem:
    if "selfadjoint_criterion" in _THEOREMS:
        return _THEOREMS["selfadjoint_criterion"]
    tp, tm, ps, ph = V("Tp"), V("Tm"), V("psi"), V("phi")
    checks = [
        "T symmetric with Ran(T - i) = Ran(T + i) = H.  For psi in dom(T*), pick phi in dom(T) with (T - i) phi = (T* - i) psi (Ran(T - i) = H);"
        " T* extends T, so (T* - i)(psi - phi) = 0",
        "for every chi in dom(T): <psi - phi, (T + i) chi> = <(T* - i)(psi - phi), chi> = 0, and Ran(T + i) = H, so psi = phi lies in dom(T): T* = T",
        _poly_zero(sub(add(V("A"), V("B"), mul(V("i"), V("c")), mul(K(-1), V("i"), V("c"))), add(V("A"), V("B"))),
                   "||(T - i) psi||^2 = ||T psi||^2 + ||psi||^2 + i <T psi, psi> - i <psi, T psi>, and symmetry makes the two inner products equal (c), so"
                   " ||(T -+ i) psi||^2 = ||T psi||^2 + ||psi||^2: T -+ i are injective"),
    ]
    theorem = UniformTheorem(
        "selfadjoint_criterion",
        "a symmetric operator T with Ran(T + i) = Ran(T - i) = H is self-adjoint",
        tuple(checks),
    )
    _THEOREMS["selfadjoint_criterion"] = theorem
    return theorem


def mult_continuous() -> UniformTheorem:
    if "mult_continuous" in _THEOREMS:
        return _THEOREMS["mult_continuous"]
    from pgi.math.riemann import riemann_base

    riemann_base()
    mult_step()
    selfadjoint_criterion()
    f, x, y = V("f"), V("x"), V("y")
    zz = add(mul(sub(f, x), sub(f, x)), mul(y, y))
    checks = [
        "phi real, Lipschitz on each [-n, n]: phi 1_[-n, n] times a step function is Lipschitz on each cell, so it is a limit of step functions with the riemann modulus;"
        " M_phi psi = lim M_{phi 1_[-n, n]} psi on dom(M_phi) = {psi : sup_n ||phi 1_[-n, n] psi|| < oo}, which contains every compactly supported step function: dense",
        _rat_equal(rsub(rdiv(K(1), mul(y, y)), rdiv(K(1), zz)), rdiv(mul(sub(f, x), sub(f, x)), mul(y, y, zz)),
                   "given y != 0: 1/y^2 - 1/|phi - z|^2 = (phi - x)^2/(y^2 |phi - z|^2) >= 0, so M_{1/(phi - z)} is bounded by 1/|y|"),
        _rat_equal(rmul(R(zz), rdiv(K(1), zz)), R(K(1)), "given |phi - z|^2 != 0: (phi - z) (phi - z)^{-1} = 1, so M_{1/(phi - z)} inverts M_phi - z: Ran(M_phi -+ i) = L2_step"),
        "M_phi is symmetric (real phi), so selfadjoint_criterion makes it self-adjoint",
        "lambda in the closed range of phi: by continuity |phi - lambda| <= eps on a short rational interval I, and v = 1_I/sqrt|I| has ||(M_phi - lambda) v|| <= eps: lambda is in the spectrum;"
        " lambda at distance d > 0 from the range: ||M_{1/(phi - lambda)}|| <= 1/d.  So sigma(M_phi) = the closure of the range of phi",
        "E(I) = M_{1_{phi^{-1}(I)}} is a projection-valued measure with M_phi = int lambda dE; <psi, E(I) psi> = int_{phi^{-1}(I)} |psi|^2, and M_phi psi = lambda psi forces"
        " psi = 0 off phi^{-1}(lambda), so lambda is an eigenvalue only if phi^{-1}(lambda) has positive length",
    ]
    k = V("k")
    checks.append(_poly_zero(sub(sub(mul(K(1, 2), k, k), mul(K(1, 2), V("c"), V("c"))), mul(K(1, 2), sub(k, V("c")), add(k, V("c")))),
                             "k^2/2 - c^2/2 = (k - c)(k + c)/2: the level set {k^2/2 = c^2/2} is {c, -c}, of length 0: k^2/2 has no eigenvalue"))
    theorem = UniformTheorem(
        "mult_continuous",
        "phi real and Lipschitz on compacts: M_phi is self-adjoint on L2_step, sigma(M_phi) = closure(range phi), E(I) = M_{1_{phi^{-1}(I)}}, eigenvalues only on level sets of positive length",
        tuple(checks),
    )
    _THEOREMS["mult_continuous"] = theorem
    return theorem


def fourier_unitary() -> UniformTheorem:
    if "fourier_unitary" in _THEOREMS:
        return _THEOREMS["fourier_unitary"]
    from pgi.math.exchange import gauss_fourier
    from pgi.math.induct import gauss_parts, ladder
    from pgi.math.l2space import diagonal_spectral

    gauss_fourier()
    gauss_parts()
    ladder()
    diagonal_spectral()
    # Fourier rules on the Hermite span: F(x f) = i (Ff)', F(f') = i k F f.  With g = F f, g1 = g':
    g, g1, k = V("g"), V("g1"), V("k")
    i_ = V("i")  # i with i^2 = -1 imposed below
    f_adag = sub(mul(i_, g1), mul(i_, k, g))  # F((x - d/dx) f) = i g' - i k g
    rhs = mul(K(-1), i_, sub(mul(k, g), g1))  # -i (k - d/dk) g
    checks = [
        _poly_zero(sub(f_adag, rhs), "F((x - d/dx) f) = i (Ff)' - i k Ff = -i (k - d/dk) Ff: F a^dagger = -i a^dagger F on the Hermite span"),
        "F(x f) = i (Ff)' differentiates e^{-i k x} under the integral (riemann.leibniz, Gaussian majorant); F(f') = i k Ff is the parts identity with vanishing boundary terms (gauss_parts)",
        "F phi_0 = phi_0: int e^{-y^2/2 - i k y} dy = sqrt(2 pi) e^{-k^2/2} (gauss_fourier after y -> sqrt(2) y), with the 1/sqrt(2 pi) normalization",
    ]
    from pgi.math.induct import _subst

    # j = i^2 = -1: (-i)^4 = i^4 = j^2
    checks.append(_poly_zero(sub(_subst(mul(V("j"), V("j")), "j", K(-1)), K(1)), "(-i)^4 = (i^2)^2 = (-1)^2 = 1, so F^4 = 1 on the basis"))
    checks.append("induction: F phi_{n+1} = F a^dagger phi_n (up to the ladder factor) = -i a^dagger (-i)^n phi_n = (-i)^{n+1} phi_{n+1}")
    checks.append("so F = sum (-i)^n P_n with |(-i)^n| = 1: by diagonal_spectral and parseval F is unitary on L2_step, ||F psi|| = ||psi||, F^{-1} = sum i^n P_n = F*")
    theorem = UniformTheorem(
        "fourier_unitary",
        "the Fourier transform is F = sum_n (-i)^n P_n in the Hermite basis: a unitary of L2_step with F^4 = 1, agreeing with the integral transform on the Hermite span",
        tuple(checks),
    )
    _THEOREMS["fourier_unitary"] = theorem
    return theorem


def momentum_spectral() -> UniformTheorem:
    if "momentum_spectral" in _THEOREMS:
        return _THEOREMS["momentum_spectral"]
    from pgi.math.induct import _subst

    fourier_unitary()
    mult_continuous()
    k = V("k")
    checks = [
        "P = F^{-1} M_k F: unitary conjugation keeps self-adjointness, spectrum and spectral measure, so P is self-adjoint with E_P(I) = F^{-1} M_{1_I} F",
        _poly_zero(sub(_subst(mul(K(-1), V("j"), k, V("g")), "j", K(-1)), mul(k, V("g"))),
                   "on the Hermite span, F(-i f') = -i (i k) Ff = -i^2 k Ff = k Ff (i^2 = -1), so P = -i d/dx there"),
        "sigma(P) = closure(range of k) = R, with no eigenvalues (each level set {k = c} has length 0)",
        "P^2/2 = F^{-1} M_{k^2/2} F: the range of k^2/2 is [0, oo) (k^2/2 >= 0 and k = sqrt(2E) reaches every E >= 0), so sigma(P^2/2) = [0, oo)",
        "and P^2/2 has no eigenvalues (mult_continuous: the level sets of k^2/2 are finite); <psi, E(I) psi> = int_{k^2/2 in I} |F psi|^2 has no atoms",
    ]
    theorem = UniformTheorem(
        "momentum_spectral",
        "P = F^{-1} M_k F is self-adjoint on L2_step with sigma(P) = R and spectral measure F^{-1} M_{1_I} F; the free Hamiltonian P^2/2 has sigma = [0, oo) and no eigenvalues",
        tuple(checks),
    )
    _THEOREMS["momentum_spectral"] = theorem
    return theorem


THEOREMS = {
    "mult_step": mult_step,
    "selfadjoint_criterion": selfadjoint_criterion,
    "mult_continuous": mult_continuous,
    "fourier_unitary": fourier_unitary,
    "momentum_spectral": momentum_spectral,
}
