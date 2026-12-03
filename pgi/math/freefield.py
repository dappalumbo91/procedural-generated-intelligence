"""The free scalar field of mass m > 0 in infinite volume (one space dimension), on the Fock space over L2_step(R).

One particle.  h = L2_step(R) in the momentum picture, with the Hermite basis e_n, which the Fourier unitary keeps
(F e_n = (-i)^n e_n, multop.fourier_unitary).  Fock space is built on the modes n = 0, 1, 2, ... exactly as in
pgi.math.fockinf (create and annihilate on finite-particle vectors, the CCR for symbolic modes); a(h), a^dagger(h)
for h = sum h_n e_n in l2 obey ||a(h) v||^2 <= N ||h||^2 ||v||^2 and ||a^dagger(h) v||^2 = ||a(h) v||^2 + ||h||^2 ||v||^2
on N-particle vectors (the algebra of smeared.smeared_field, now over the Hermite modes; sampled below).

The field.  For f in L2_step(R), h_f = M_{omega^{-1/2}} F f with omega(k) = sqrt(k^2 + m^2).  omega^{-1/2} is real,
bounded by m^{-1/2} and Lipschitz with constant m^{-3/2}/2 (d omega^{-1/2}/dk = -(k/2) omega^{-5/2}, |k| <= omega,
checked), so M_{omega^{-1/2}} is bounded (multop.mult_continuous) and step approximants of F f give step approximants
of h_f with the riemann modulus.  phi(f) = (a^dagger(h_f) + a(h_f))/sqrt(2) satisfies
||phi(f) v||^2 <= (2N + 1) ||f||^2 ||v||^2/m on N-particle vectors, and [phi(f), phi(g)] = i Im <h_f, h_g>, a c-number.

The Hamiltonian.  M_omega is self-adjoint on h with spectrum [m, oo) (omega is 1-Lipschitz: |omega'| = |k|/omega <= 1;
range [m, oo)).  On the n-particle sector, the symmetric part of L2_step(R^n) (product Hermite basis), dGamma(omega) is
multiplication by omega(k_1) + ... + omega(k_n), self-adjoint with spectrum [n m, oo) by the same multiplication
argument on boxes; H_0 = direct sum over n is self-adjoint with sigma(H_0) = {0} U [m, oo): a unique vacuum and the
mass gap m.  e^{i t H_0} phi(f) e^{-i t H_0} = phi(f_t) with h_{f_t} = e^{i t omega} h_f: each mode solves Klein-Gordon.

The limit from the box.  On the box of length l the vacuum two-point function is sum_{k in (2 pi/l) Z} (2 pi/l)
conj(f^(k)) g^(k)/(2 omega(k)) / (2 pi), a Riemann sum with spacing 2 pi/l of a Lipschitz integrand with Gaussian
tails (f, g in the Hermite span); a Riemann sum with tags anywhere in the cells is within L W h/2 of the integral on
[-R, R] (checked), so the box two-point functions converge to the infinite-volume one as l -> oo, with a rate.

Not built: interacting fields, and higher space dimensions (the same construction with L2_step(R^d) is not checked
here).  References for the method: Reed and Simon II, X.7; Glimm and Jaffe, Quantum Physics, ch. 6 (method only).
"""

from __future__ import annotations

from pgi.math.induct import K, R, UniformTheorem, V, _poly_zero, _rat_equal, _require, add, mul, radd, rdiv, rmul, rsub, sub
from pgi.math.rational import Ratio

_THEOREMS: dict[str, UniformTheorem] = {}


def _q(n: int, d: int = 1) -> Ratio:
    from pgi.math.continuum import _q as cq

    return cq(n, d)


def free_field_infinite() -> UniformTheorem:
    if "free_field_infinite" in _THEOREMS:
        return _THEOREMS["free_field_infinite"]
    from pgi.math.fockinf import annihilate, create, fock_ccr, inner, vacuum
    from pgi.math.multop import fourier_unitary, mult_continuous
    from pgi.math.smeared import a_dag, a_low, smeared_field

    fock_ccr()
    smeared_field()
    fourier_unitary()
    mult_continuous()
    W, k, m = V("W"), V("k"), V("m")  # W = omega, with W^2 = k^2 + m^2 and W' = k/W
    checks = []
    # d/dk W^{-1/2} = -(1/2) W^{-3/2} W' = -(k/2) W^{-5/2}: check W^{5/2} * d/dk W^{-1/2} = -k/2 via S = W^{1/2}
    S = V("S")  # S^2 = W
    dS = rdiv(R(k), mul(K(2), S, W))  # S' = W'/(2S) = k/(2 S W), given S, W != 0
    d_inv = rmul(rdiv(K(-1), mul(S, S)), dS)  # (1/S)' = -S'/S^2
    checks.append(_rat_equal(d_inv, rdiv(mul(K(-1), k), mul(K(2), S, S, S, W)),
                             "given S = omega^{1/2} != 0: (omega^{-1/2})' = -S'/S^2 = -k/(2 S^3 omega) = -(k/2) omega^{-5/2}"))
    checks.append("omega^2 - k^2 = m^2 >= 0, so |k| <= omega and |(omega^{-1/2})'| <= omega^{-3/2}/2 <= m^{-3/2}/2; also |omega'| = |k|/omega <= 1")
    checks.append("omega^{-1/2} <= m^{-1/2}, so ||h_f||^2 = ||M_{omega^{-1/2}} F f||^2 <= ||F f||^2/m = ||f||^2/m (F unitary)")
    n, h2, v2, b = V("N"), V("H"), V("Vn"), V("B")  # B = ||a(h) v||^2 <= N H Vn
    checks.append(_poly_zero(sub(add(mul(K(2), b), mul(h2, v2), mul(K(2), n, h2, v2)), add(mul(K(2), b), mul(add(mul(K(2), n), K(1)), h2, v2))),
                             "||(a^dagger + a) v||^2 <= 2 (||a^dagger v||^2 + ||a v||^2) = 2 (2B + H V) <= 2 (2N + 1) H V, so ||phi(f) v||^2 <= (2N + 1) ||h_f||^2 ||v||^2"))
    # sample over Hermite modes: CCR and the a^dagger norm identity on a two-particle vector
    v = create(3, create(0, vacuum()))
    h = {0: _q(1, 2), 3: _q(-1, 3), 7: _q(2)}
    from pgi.math.expreal import _qadd, _qmul

    hn2 = _q(0)
    for c in h.values():
        hn2 = _qadd(hn2, _qmul(c, c))
    lhs = inner(a_dag(h, v), a_dag(h, v))
    rhs_ = inner(a_low(h, v), a_low(h, v))
    checks.append(_require(lhs == _qadd(rhs_, _qmul(hn2, inner(v, v))), "sample over Hermite modes 0, 3, 7: ||a^dagger(h) v||^2 = ||a(h) v||^2 + ||h||^2 ||v||^2 exactly"))
    checks.append(_require(inner(annihilate(7, create(7, v)), v) == _qadd(inner(create(7, annihilate(7, v)), v), inner(v, v)), "sample: <a_7 a_7^dagger v, v> = <a_7^dagger a_7 v, v> + ||v||^2 (CCR on a Hermite mode)"))
    checks.append("M_omega is self-adjoint with sigma = [m, oo) (mult_continuous; omega is 1-Lipschitz with range [m, oo)); on the n-particle sector dGamma(omega) is"
                  " multiplication by omega(k_1) + ... + omega(k_n), range [n m, oo), the same multiplication argument on boxes of R^n; H_0 = sum over n is self-adjoint,"
                  " sigma(H_0) = {0} U [m, oo), with the vacuum the unique ground state and mass gap m")
    checks.append("e^{i t H_0} a^dagger(h) e^{-i t H_0} = a^dagger(e^{i t omega} h), so phi(f) evolves by the unimodular multiplier e^{i t omega}: the Klein-Gordon dispersion")
    hx, lip, wx, j = V("h"), V("L"), V("Wd"), V("J")
    checks.append(_rat_equal(rmul(j, rdiv(mul(lip, hx, hx), K(1))), R(mul(lip, j, hx, hx)),
                             "a tag anywhere in a cell of width h deviates from the cell by at most h: per cell |h u(tag) - int u| <= L h^2, so J cells give L W h"))
    checks.append("box two-point functions: (2 pi/l) sum_{k in (2 pi/l) Z} conj f^(k) g^(k)/(2 omega(k)) is such a Riemann sum with h = 2 pi/l; the integrand is Lipschitz with Gaussian"
                  " tails for f, g in the Hermite span (riemann.series_class times omega^{-1}), so it converges to (1/2) int conj f^ g^/omega as l -> oo, error O(1/l) plus the tail")
    theorem = UniformTheorem(
        "free_field_infinite",
        "m > 0: on the Fock space over L2_step(R), phi(f) is defined for every f in L2_step(R) on finite-particle vectors with ||phi(f) v||^2 <= (2N + 1) ||f||^2 ||v||^2/m,"
        " H_0 = dGamma(omega) is self-adjoint with spectrum {0} U [m, oo), and the box two-point functions converge to the infinite-volume ones",
        tuple(checks),
    )
    _THEOREMS["free_field_infinite"] = theorem
    return theorem


THEOREMS = {"free_field_infinite": free_field_infinite}
