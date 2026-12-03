"""Coulomb: no eigenvalues in (0, oo), and [0, oo) in the essential spectrum, checked for every partial wave.

Radial equation.  For h_l = -d^2/(2 dr^2) + l (l+1)/(2 r^2) - 1/r and E = k^2/2 > 0 (k > 0), h_l u = E u is
u'' = -p u with p(r) = k^2 + 2/r - L/r^2, L = l (l + 1), given r != 0 (checked).

No positive eigenvalues.  The energy W = u'^2 + p u^2 has W' = p' u^2 (checked from u'' = -p u), and with s = 1/r,
p' = -2 s^2 (1 - L s).  For r >= r0 = max(1, L, 2L/k^2 rounded up): p >= k^2/2, p <= k^2 + 2, and -2/r^2 <= p' <= 0, so
W' >= -(2/r^2) u^2 >= -(4/(k^2 r^2)) W, and G = W e^{-4/(k^2 r)} has G' = (W' + 4 W/(k^2 r^2)) e^{-4/(k^2 r)} >= 0:
W(r) >= c = W(r0) e^{-4/(k^2 r0)}, while W <= W(r0).  If W(r0) = 0 then u = 0 on [r0, oo), and V = u^2 + u'^2 has
|V'| <= (1 + |p|) V (checked), so u = 0 on all of (0, oo) by Gronwall backwards: a nonzero solution has c > 0.
(u u')' = u'^2 - p u^2 (checked) and 2 |u u'| <= p u^2 + u'^2/p (the square (p u - u')^2/p, given p != 0) give, on
any [a, a + T] in [r0, oo), 2 int p u^2 >= c T - 2 B with B = W(r0) max(1, 2/k^2); so int_a^{a+T} u^2 >= B/(2 (k^2 + 2))
for T = 4B/c, and int_{r0}^oo u^2 = oo.  No nonzero C^2 solution is square-integrable at infinity, so h_l has no
eigenvalue in (0, oo), for every l.  The integrals are Riemann integrals of C^1 functions (Lipschitz on compacts),
checked in pgi.math.riemann.

Essential spectrum.  The Weyl vectors of coulombcont at radii R_{j+1} >= R_j + 2 have disjoint supports
[R^2 - R, R^2 + R] ((R + 2)^2 - (R + 2) - (R^2 + R) = 2R + 2 > 0, checked), so they are orthogonal, with
||(h_l - E) u_j|| <= eps_j ||u_j||, eps_j -> 0.  If E were outside sigma_ess, then E is in the resolvent set or an
isolated eigenvalue with finite-rank projection P; (h_l - E) has a bounded inverse C on Ran(1 - P), P v_j -> 0 for the
orthonormal v_j (Bessel against a finite basis), so 1 <- ||(1 - P) v_j|| <= C eps_j -> 0, a contradiction.  So
[0, oo) lies in sigma_ess(h_l), and in sigma_ess(H).

Cited, not checked: that h_l is self-adjoint (the l = 0 Dirichlet realization; Kato-Rellich for H), that an
eigenfunction is a C^2 solution of the radial equation (ODE regularity), the partial-wave decomposition of H,
sigma_ess in [0, oo) (Weyl's theorem on relatively compact perturbations), and absolute continuity on (0, oo).
References: Teschl, Mathematical Methods in Quantum Mechanics, ch. 9-10; Reed and Simon IV, XIII.
"""

from __future__ import annotations

from pgi.math.expreal import _qle
from pgi.math.induct import K, R, UniformTheorem, V, _derive, _poly_zero, _rat_equal, _require, _subst, add, mul, radd, rdiv, rmul, rsub, sub
from pgi.math.kernel import NotExact
from pgi.math.rational import Ratio

PREMISE = (
    "absolute continuity on (0, oo), cited, not checked; the self-adjointness of h_l, C^2 regularity of its eigenfunctions and the partial-wave"
    " decomposition of H are checked in pgi.math.hydrogen"
)

_THEOREMS: dict[str, UniformTheorem] = {}


def _q(n: int, d: int = 1) -> Ratio:
    from pgi.math.continuum import _q as cq

    return cq(n, d)


def energy_radius(k: Ratio, ell: int) -> int:
    """r0 = max(1, L, ceil(2L/k^2)), L = l (l + 1): past r0, k^2/2 <= p <= k^2 + 2 and -2/r^2 <= p' <= 0."""
    if k.num <= 0:
        raise NotExact("the energy E = k^2/2 needs k > 0")
    if ell < 0:
        raise NotExact("a partial wave needs l >= 0")
    big = ell * (ell + 1)
    need = 2 * big * k.den * k.den
    q = k.num * k.num
    return max(1, big, -(-need // q))


def coulomb_no_positive() -> UniformTheorem:
    if "coulomb_no_positive" in _THEOREMS:
        return _THEOREMS["coulomb_no_positive"]
    from pgi.math.riemann import ftc, riemann_rules

    ftc()
    riemann_rules()
    r, s, kk, L, u, u1, p, p1 = V("r"), V("s"), V("k"), V("L"), V("u"), V("u1"), V("p"), V("p1")
    checks = []
    # h_l u = (k^2/2) u  <=>  u'' = -(k^2 + 2/r - L/r^2) u, given r != 0
    u2 = V("u2")
    lhs = radd(rmul(K(-1, 2), R(u2)), rmul(rsub(rdiv(L, mul(K(2), r, r)), rdiv(K(1), r)), R(u)))
    pr = radd(R(mul(kk, kk)), rsub(rdiv(K(2), r), rdiv(L, mul(r, r))))
    checks.append(_rat_equal(rsub(lhs, rmul(R(mul(K(1, 2), kk, kk)), R(u))), rmul(K(-1, 2), radd(R(u2), rmul(pr, R(u)))),
                             "given r != 0: -u''/2 + (L/(2r^2) - 1/r) u - (k^2/2) u = -(u'' + p u)/2, p = k^2 + 2/r - L/r^2: h_l u = E u iff u'' = -p u"))
    w = add(mul(u1, u1), mul(p, u, u))
    dw = _derive(w, {"u": u1, "u1": mul(K(-1), p, u), "p": p1})
    checks.append(_poly_zero(sub(dw, mul(p1, u, u)), "W = u'^2 + p u^2 has W' = p' u^2 when u'' = -p u"))
    ps = add(mul(kk, kk), mul(K(2), s), mul(K(-1), L, s, s))
    dps = _derive(ps, {"s": mul(K(-1), s, s)})
    checks.append(_poly_zero(sub(dps, mul(K(-2), s, s, sub(K(1), mul(L, s)))), "with s = 1/r (ds/dr = -s^2): p' = -2 s^2 (1 - L s), so -2/r^2 <= p' <= 0 once L s <= 1"))
    checks.append("for r >= r0 = energy_radius(k, l): L/r^2 <= k^2/2 gives p >= k^2/2, 2/r <= 2 gives p <= k^2 + 2, and r >= L gives 1 - L s >= 0")
    # Gronwall: G = W e^{phi}, phi = -4/(k^2 r): phi' = 4/(k^2 r^2) = 4 s^2/k^2
    phi = mul(V("c4"), s)  # c4 = -4/k^2
    dphi = _derive(phi, {"s": mul(K(-1), s, s)})
    checks.append(_poly_zero(sub(dphi, mul(K(-1), V("c4"), s, s)), "phi = -4 s/k^2 has phi' = 4 s^2/k^2 = 4/(k^2 r^2)"))
    checks.append(_rat_equal(rmul(rdiv(K(4), mul(kk, kk, r, r)), rmul(rdiv(mul(kk, kk), K(2)), R(V("U")))), rdiv(mul(K(2), V("U")), mul(r, r)),
                             "given k, r != 0: (4/(k^2 r^2)) (k^2/2) u^2 = 2 u^2/r^2, so 4 W/(k^2 r^2) >= 2 u^2/r^2 >= -p' u^2 and G' = (W' + phi' W) e^{phi} >= 0"))
    checks.append("G nondecreasing and e^{phi} <= 1 give W(r) >= c = W(r0) e^{-4/(k^2 r0)} on [r0, oo); W' = p' u^2 <= 0 gives W <= W(r0)")
    vv = add(mul(u, u), mul(u1, u1))
    dv = _derive(vv, {"u": u1, "u1": mul(K(-1), p, u)})
    checks.append(_poly_zero(sub(dv, mul(K(2), u, u1, sub(K(1), p))), "V = u^2 + u'^2 has V' = 2 u u' (1 - p), and 2|u u'| <= V, so |V'| <= |1 - p| V: Gronwall gives uniqueness"))
    checks.append(_poly_zero(sub(add(mul(u, u), mul(u1, u1), mul(K(-2), u, u1)), mul(sub(u, u1), sub(u, u1))), "2 u u' <= u^2 + u'^2 from (u - u')^2 >= 0"))
    checks.append("so W(r0) = 0 forces u = 0 on [r0, oo) (0 <= p u^2 <= W <= 0) and then on (0, r0] (V(r0) = 0, backwards Gronwall): a nonzero solution has c > 0")
    duu = _derive(mul(u, u1), {"u": u1, "u1": mul(K(-1), p, u)})
    checks.append(_poly_zero(sub(duu, sub(mul(u1, u1), mul(p, u, u))), "(u u')' = u'^2 - p u^2 when u'' = -p u"))
    checks.append(_rat_equal(rdiv(mul(sub(mul(p, u), u1), sub(mul(p, u), u1)), p), radd(R(sub(mul(p, u, u), mul(K(2), u, u1))), rdiv(mul(u1, u1), p)),
                             "given p != 0: (p u - u')^2/p = p u^2 - 2 u u' + u'^2/p >= 0 for p > 0, so 2|u u'| <= p u^2 + u'^2/p <= W max(1, 1/p)"))
    c, b = V("c"), V("B")
    checks.append(_rat_equal(rsub(rmul(R(c), rdiv(mul(K(4), b), c)), R(mul(K(2), b))), R(mul(K(2), b)),
                             "given c != 0, T = 4B/c: c T - 2B = 2B, so 2 int_a^{a+T} p u^2 >= 2B"))
    checks.append(_rat_equal(rdiv(b, add(mul(kk, kk), K(2))), rmul(rdiv(K(1), add(mul(kk, kk), K(2))), R(b)),
                             "given k^2 + 2 != 0: p <= k^2 + 2 turns int p u^2 >= B into int_a^{a+T} u^2 >= B/(k^2 + 2) > 0 on every such interval: int u^2 = oo"))
    checks.append("2 int p u^2 = int W - [u u'] >= c T - 2B uses int W >= c T (monotonicity) and |[u u']| <= 2 max |u u'| <= W(r0) max(1, 2/k^2) = B (FTC)")
    for kv, ell in ((_q(1), 0), (_q(1, 2), 1), (_q(3), 4)):
        r0 = energy_radius(kv, ell)
        big = ell * (ell + 1)
        ok = _qle(_q(big, r0 * r0), _q(kv.num * kv.num, 2 * kv.den * kv.den)) and big <= r0 and r0 >= 1
        checks.append(_require(ok, f"sample k = {kv.num}/{kv.den}, l = {ell}: r0 = {r0} has L/r0^2 <= k^2/2 and r0 >= L"))
    theorem = UniformTheorem(
        "coulomb_no_positive",
        "E = k^2/2 > 0, every l >= 0: no nonzero C^2 solution of h_l u = E u is square-integrable at infinity, so h_l (and H) has no eigenvalue in (0, oo)",
        tuple(checks),
        premise=PREMISE,
    )
    _THEOREMS["coulomb_no_positive"] = theorem
    return theorem


def coulomb_ess_lower() -> UniformTheorem:
    if "coulomb_ess_lower" in _THEOREMS:
        return _THEOREMS["coulomb_ess_lower"]
    from pgi.math.coulombcont import coulomb_weyl

    coulomb_weyl()
    rr = V("R")
    checks = [
        _poly_zero(sub(sub(sub(mul(add(rr, K(2)), add(rr, K(2))), add(rr, K(2))), add(mul(rr, rr), rr)), add(mul(K(2), rr), K(2))),
                   "(R + 2)^2 - (R + 2) - (R^2 + R) = 2R + 2 > 0 for R >= 1: radii R_{j+1} >= R_j + 2 give disjoint supports [R^2 - R, R^2 + R]"),
        "choose R_j = max(weyl_radius(k, l, 1/j), R_{j-1} + 2): the u_j are orthogonal with ||(h_l - E) u_j|| <= ||u_j||/j",
        _rat_equal(rsub(rdiv(mul(V("kp"), V("kp"), V("G1")), mul(V("G0"), rr, rr)), rdiv(mul(V("k"), V("k"), V("G1")), mul(V("G0"), rr, rr))),
                   rdiv(mul(sub(mul(V("kp"), V("kp")), mul(V("k"), V("k"))), V("G1")), mul(V("G0"), rr, rr)),
                   "given G0, R != 0: only the term k^2 G1/(G0 R^2) depends on k, and it grows with k^2; so for real k >= 0 a rational k+ >= k"
                   " gives a valid radius weyl_radius(k+, l, eps): every real E = k^2/2 >= 0, with no appeal to closedness of the spectrum"),
        "E outside sigma_ess would be resolvent or an isolated eigenvalue with finite-rank projection P; (h_l - E)^{-1} on Ran(1 - P) has norm C,"
        " P v_j -> 0 for the orthonormal v_j by Bessel against a finite basis, so 1 <- ||(1 - P) v_j|| <= C/j -> 0: impossible",
    ]
    from pgi.math.coulombcont import weyl_radius

    prev = 0
    for j in (2, 4):
        rj = max(weyl_radius(_q(1), 0, _q(1, j)), prev + 2)
        checks.append(_require(rj >= prev + 2, f"sample k = 1, l = 0: R_{j} = {rj} for eps = 1/{j}"))
        prev = rj
    theorem = UniformTheorem(
        "coulomb_ess_lower",
        "every E >= 0 is in the essential spectrum of each h_l and of H, by orthogonal Weyl sequences with disjoint supports",
        tuple(checks),
        premise=PREMISE,
    )
    _THEOREMS["coulomb_ess_lower"] = theorem
    return theorem


THEOREMS = {
    "coulomb_no_positive": coulomb_no_positive,
    "coulomb_ess_lower": coulomb_ess_lower,
}
