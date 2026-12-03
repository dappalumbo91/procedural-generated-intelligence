"""Coulomb's continuous spectrum: checked Weyl sequences and regular continuum waves for every l.

Units: hbar = m_e = e^2/(4 pi eps0) = 1, H = -Delta/2 - 1/r on L2(R^3).  In the partial wave l the radial operator is
    h_l u = -u''/2 + l(l+1)/(2 r^2) u - u/r   on L2((0, oo), dr).

Weyl sequences.  For E = k^2/2, k rational, take u(r) = g((r - c)/R) e^{ikr} with g(y) = (1 - y^2)^3 on [-1, 1]
(C^2, with g, g', g'' vanishing at +-1) and c = R^2, so u is supported in [R^2 - R, R^2 + R], away from r = 0.  The
product rule gives (-d^2/2 - k^2/2)(g_R e^{ikr}) = e^{ikr}(-g_R''/2 - i k g_R'), and on the support 1/r <= 1/(R^2 - R).
With G_j = int_{-1}^{1} (g^{(j)})^2, exact rationals, ||g_R||^2 = R G_0, ||g_R'||^2 = G_1/R, ||g_R''||^2 = G_2/R^3, so
    ||(h_l - E) u|| / ||u|| <= sqrt(G_2/G_0)/(2 R^2) + |k| sqrt(G_1/G_0)/R + 1/(R^2 - R) + l(l+1)/(2 (R^2 - R)^2),
and weyl_radius certifies an integer R for every eps > 0.  So every E = k^2/2 with k rational is an approximate
eigenvalue of h_l, and by closedness of the spectrum every E >= 0 lies in the spectrum of h_l, hence of H.

Continuum waves.  The regular solution u = sum_n a_n rho^{n+l+1}, rho = k r, of u'' + (1 - 2 eta/rho - l(l+1)/rho^2) u = 0,
eta = -1/k, has n (n + 2l + 1) a_n = 2 eta a_{n-1} - a_{n-2} (checked for symbolic n, l, eta), rational coefficients for
rational k, and |a_n| <= M^n/n! with M = 2|eta| + 1 (checked as a polynomial with nonnegative coefficients), so it is an
entire function and a checked real at every rational rho, with tail exp_tail(M rho, N).

Cited, not checked: that H and h_l are self-adjoint (Kato-Rellich; the l = 0 Dirichlet realization), Weyl's criterion
and closedness of the spectrum, the partial-wave decomposition of H, and the reverse inclusion with the nature of the
spectrum: sigma_ess(H) = [0, oo) (Weyl's theorem on relatively compact perturbations), no eigenvalues in (0, oo) (Kato),
and absolute continuity there (Reed and Simon IV, XIII; Teschl, Mathematical Methods in Quantum Mechanics, ch. 10).
"""

from __future__ import annotations

from math import factorial

from pgi.math.expreal import _qabs, _qadd, _qle, _qmul, _qsub, exp_start, exp_tail
from pgi.math.induct import K, UniformTheorem, V, _derive, _poly_zero, _rat_equal, _require, add, mul, rdiv, rmul, sub
from pgi.math.kernel import NotExact
from pgi.math.poly import MPoly
from pgi.math.rational import Ratio

PREMISE = (
    "absolute continuity on (0, oo), Weyl's criterion and closedness of the spectrum, cited, not checked; the self-adjointness"
    " of H and h_l (Kato-Rellich), the partial-wave decomposition and sigma_ess = [0, oo) in the upper direction are checked"
    " in pgi.math.hydrogen, the last using the cited Kummer-function asymptotics;"
    " [0, oo) in sigma_ess and no eigenvalues in (0, oo) are checked in pgi.math.coulombpt"
)

_THEOREMS: dict[str, UniformTheorem] = {}


def _q(n: int, d: int = 1) -> Ratio:
    from pgi.math.continuum import _q as cq

    return cq(n, d)


def _nonneg_coeffs(poly: MPoly) -> bool:
    return all(coeff.num >= 0 for _m, coeff in poly.terms)


def _bump_moments() -> tuple[Ratio, Ratio, Ratio]:
    """G_0, G_1, G_2 = int_{-1}^{1} (g^{(j)})^2 for g = (1 - y^2)^3, exactly."""
    from pgi.math.poly import mpoly_diff

    y = V("y")
    g = mul(sub(K(1), mul(y, y)), sub(K(1), mul(y, y)), sub(K(1), mul(y, y)))
    g1 = mpoly_diff(g, "y")
    g2 = mpoly_diff(g1, "y")
    return tuple(_integrate_sym(mul(p, p)) for p in (g, g1, g2))


def _integrate_sym(poly: MPoly) -> Ratio:
    """int_{-1}^{1} of a polynomial in y: sum over even powers of 2 c/(e + 1)."""
    total = _q(0)
    for monom, coeff in poly.terms:
        e = monom[0] if monom else 0
        if e % 2 == 0:
            total = _qadd(total, _q(2 * coeff.num, coeff.den * (e + 1)))
    return total


def weyl_terms(k: Ratio, ell: int, r: int) -> tuple[Ratio, Ratio, Ratio, Ratio]:
    """Squares of the first two terms and the last two terms of the Weyl bound at integer R >= 2."""
    if r < 2:
        raise NotExact("the Weyl radius must be an integer R >= 2")
    if ell < 0:
        raise NotExact("a partial wave needs l >= 0")
    g0, g1, g2 = _bump_moments()
    t1 = _q(g2.num * g0.den, g2.den * g0.num * 4 * r**4)
    t2 = _qmul(_qmul(k, k), _q(g1.num * g0.den, g1.den * g0.num * r * r))
    gap = r * r - r
    t3 = _q(1, gap)
    t4 = _q(ell * (ell + 1), 2 * gap * gap)
    return t1, t2, t3, t4


def weyl_radius(k: Ratio, ell: int, eps: Ratio, budget: int = 1 << 40) -> int:
    """An integer R with ||(h_l - k^2/2) u_R|| <= eps ||u_R||: each of the four terms at most eps/4."""
    if eps.num <= 0:
        raise NotExact("a tolerance for a Weyl sequence must be a positive rational")
    quarter = _q(eps.num, 4 * eps.den)
    q2 = _qmul(quarter, quarter)
    r = 2
    while r < budget:
        t1, t2, t3, t4 = weyl_terms(k, ell, r)
        if _qle(t1, q2) and _qle(t2, q2) and _qle(t3, quarter) and _qle(t4, quarter):
            return r
        r *= 2
    raise NotExact("no Weyl radius within the work budget; left open")


def coulomb_weyl() -> UniformTheorem:
    if "coulomb_weyl" in _THEOREMS:
        return _THEOREMS["coulomb_weyl"]
    from pgi.math.poly import mpoly_diff

    checks = []
    y = V("y")
    g = mul(sub(K(1), mul(y, y)), sub(K(1), mul(y, y)), sub(K(1), mul(y, y)))
    g1 = mpoly_diff(g, "y")
    g2 = mpoly_diff(g1, "y")
    from pgi.math.induct import _subst

    for p, name in ((g, "g"), (g1, "g'"), (g2, "g''")):
        for end in (1, -1):
            _require(_poly_zero_value(_subst(p, "y", K(end))), f"{name}({end}) = 0")
    checks.append("g = (1 - y^2)^3: g, g', g'' vanish at y = +-1, so g extended by 0 is C^2 and u_R lies in the domain of h_l, supported in [R^2 - R, R^2 + R]")
    G, G1, G2, Ev, w, kk = V("G"), V("G1"), V("G2"), V("E"), V("w"), V("k")  # E = e^{ikr}, w = i k, w^2 = -k^2
    second = _derive(_derive(mul(G, Ev), {"G": G1, "E": mul(w, Ev)}), {"G": G1, "G1": G2, "E": mul(w, Ev)})
    lhs = sub(mul(K(-1, 2), second), mul(K(-1, 2), mul(w, w), G, Ev))  # -(gE)''/2 + w^2/2 g E, and w^2/2 = -k^2/2 = -E_energy
    rhs = mul(Ev, add(mul(K(-1, 2), G2), mul(K(-1), w, G1)))
    checks.append(_poly_zero(sub(lhs, rhs), "(-d^2/2 - k^2/2)(g e^{ikr}) = e^{ikr} (-g''/2 - i k g'), with w = i k and w^2 = -k^2"))
    R_, s = V("R"), V("s")
    checks.append(
        _rat_equal(
            rmul(rdiv(K(1), mul(R_, R_)), R_),
            rdiv(K(1), R_),
            "g_R(r) = g((r - c)/R), g_R' = g'/R: substituting r = c + R y (dr = R dy), ||g_R'||^2 = R^{-2} R G_1 = G_1/R, given R nonzero",
        )
    )
    checks.append(
        _rat_equal(
            rmul(rdiv(K(1), mul(R_, R_, R_, R_)), R_),
            rdiv(K(1), mul(R_, R_, R_)),
            "g_R'' = g''/R^2: ||g_R''||^2 = R^{-4} R G_2 = G_2/R^3, and ||g_R||^2 = R G_0",
        )
    )
    checks.append(
        _poly_zero(
            sub(sub(mul(R_, R_), R_), mul(R_, sub(R_, K(1)))),
            "c - R = R^2 - R = R (R - 1) > 0 for R >= 2, so 1/r <= 1/(R^2 - R) and l(l+1)/(2 r^2) <= l(l+1)/(2 (R^2 - R)^2) on the support",
        )
    )
    g0, gg1, gg2 = _bump_moments()
    _require(g0.num > 0 and gg1.num > 0 and gg2.num > 0, "G_0, G_1, G_2 > 0")
    checks.append(f"G_0 = {g0.num}/{g0.den}, G_1 = {gg1.num}/{gg1.den}, G_2 = {gg2.num}/{gg2.den}, exact integrals of polynomials on [-1, 1]")
    checks.append(
        "triangle inequality: ||(h_l - E) u|| <= ||g_R''||/2 + |k| ||g_R'|| + ||u/r|| + ||l(l+1) u/(2 r^2)||, divided by ||u|| = sqrt(R G_0);"
        " each term is compared with eps/4 through its square, so no square root is approximated"
    )
    samples = []
    for kv, ell, ev in ((_q(1), 0, _q(1, 10)), (_q(3, 2), 2, _q(1, 100)), (_q(1, 1000), 1, _q(1, 10)), (_q(0), 0, _q(1, 10))):
        samples.append((kv, ell, ev, weyl_radius(kv, ell, ev)))
    for kv, ell, ev, r in samples:
        checks.append(f"E = k^2/2 at k = {kv.num}/{kv.den}, l = {ell}: R = {r} gives ||(h_l - E) u|| <= {ev.num}/{ev.den} ||u||")
    checks.append("so every E = k^2/2, k rational, is an approximate eigenvalue; these E are dense in [0, oo), and the spectrum is closed, so [0, oo) lies in the spectrum")
    theorem = UniformTheorem(
        "coulomb_weyl",
        "H = -Delta/2 - 1/r: every E >= 0 is in the spectrum of each radial h_l and of H, by checked Weyl sequences with an integer radius for every eps > 0",
        tuple(checks),
        premise=PREMISE,
    )
    _THEOREMS["coulomb_weyl"] = theorem
    return theorem


def _poly_zero_value(poly: MPoly) -> bool:
    from pgi.math.poly import mpoly_eq

    return mpoly_eq(poly, K(0))


def wave_coefficients(k: Ratio, ell: int, n: int) -> list[Ratio]:
    """a_0 = 1, n (n + 2l + 1) a_n = 2 eta a_{n-1} - a_{n-2}, eta = -1/k."""
    if k.num == 0:
        raise NotExact("a continuum wave needs k != 0")
    if ell < 0 or n < 0:
        raise NotExact("a partial wave needs l >= 0 and a cutoff n >= 0")
    eta = _q(-k.den, k.num) if k.num > 0 else _q(k.den, -k.num)
    out = [_q(1)]
    for m in range(1, n + 1):
        prev2 = out[m - 2] if m >= 2 else _q(0)
        top = _qsub(_qmul(_q(2), _qmul(eta, out[m - 1])), prev2)
        out.append(_q(top.num, top.den * m * (m + 2 * ell + 1)))
    return out


def wave_enclose(k: Ratio, ell: int, rho: Ratio, n: int) -> tuple[Ratio, Ratio]:
    """sum_{m <= N} a_m rho^{m+l+1} +- rho^{l+1} exp_tail(M |rho|, N), M = 2|eta| + 1."""
    coeffs = wave_coefficients(k, ell, n)
    eta = _qabs(_q(k.den, k.num))
    big = _qadd(_qmul(_q(2), eta), _q(1))
    total = _q(0)
    for m, a in enumerate(coeffs):
        total = _qadd(total, _qmul(a, _q(rho.num ** (m + ell + 1), rho.den ** (m + ell + 1))))
    q = _qmul(big, _qabs(rho))
    if n < exp_start(q):
        raise NotExact("the series modulus starts later at this radius")
    rl = _qabs(_q(rho.num ** (ell + 1), rho.den ** (ell + 1)))
    tail = _qmul(rl, exp_tail(q, n))
    return _qsub(total, tail), _qadd(total, tail)


def coulomb_waves() -> UniformTheorem:
    if "coulomb_waves" in _THEOREMS:
        return _THEOREMS["coulomb_waves"]
    checks = []
    n, l, eta = V("n"), V("l"), V("eta")
    A, B, C, rho = V("A"), V("B"), V("C"), V("rho")  # a_n, a_{n-1}, a_{n-2}
    # coefficient of rho^{n+l-1} in u'' + (1 - 2 eta/rho - l(l+1)/rho^2) u
    coeff = add(mul(add(n, l, K(1)), add(n, l), A), mul(K(-1), l, add(l, K(1)), A), mul(K(-2), eta, B), C)
    rec = add(mul(n, add(n, mul(K(2), l), K(1)), A), mul(K(-2), eta, B), C)
    checks.append(
        _poly_zero(
            sub(coeff, rec),
            "the coefficient of rho^{n+l-1} is [(n+l+1)(n+l) - l(l+1)] a_n - 2 eta a_{n-1} + a_{n-2} = n (n + 2l + 1) a_n - 2 eta a_{n-1} + a_{n-2}, for symbolic n, l, eta",
        )
    )
    checks.append("so a_0 = 1 and n (n + 2l + 1) a_n = 2 eta a_{n-1} - a_{n-2} (n >= 1, divisor n (n + 2l + 1) >= 2 nonzero) make the series solve the radial equation term by term")
    h, t = V("h"), V("t")  # h = |eta| >= 0, M = 2h + 1 + t, t >= 0
    M = add(mul(K(2), h), K(1), t)
    gap = sub(sub(mul(add(n, mul(K(2), l), K(1)), M, M), mul(K(2), h, M)), sub(n, K(1)))
    checks.append(
        _require(
            _nonneg_coeffs(gap),
            "(n + 2l + 1) M^2 - 2|eta| M - (n - 1) has nonnegative coefficients in n, l, |eta|, t >= 0 for M = 2|eta| + 1 + t: so |a_n| <= M^n/n! by induction from a_0 = 1, |a_1| <= |eta|",
        )
    )
    checks.append("hence |sum_{m > N} a_m rho^{m+l+1}| <= |rho|^{l+1} exp_tail(M |rho|, N) by exp_cauchy: u is entire and a checked real at rational rho")
    lo, hi = wave_enclose(_q(1), 0, _q(1), 20)
    _require(_qle(lo, hi), "enclosure ordered")
    checks.append(_require(_qle(_qsub(hi, lo), _q(1, 10**6)), "sample k = 1, l = 0, rho = 1: u enclosed to within 10^{-6} at N = 20"))
    coeffs = wave_coefficients(_q(2), 1, 6)
    for m in range(2, 7):
        eta_v = _q(-1, 2)
        lhs_v = _qmul(_q(m * (m + 2 + 1)), coeffs[m])
        rhs_v = _qsub(_qmul(_q(2), _qmul(eta_v, coeffs[m - 1])), coeffs[m - 2])
        _require(lhs_v == rhs_v, f"sample recurrence at m = {m}")
    checks.append("sample k = 2, l = 1: the computed coefficients satisfy the recurrence exactly for m = 2..6")
    theorem = UniformTheorem(
        "coulomb_waves",
        "k != 0 rational, l >= 0: the regular Coulomb wave u = sum a_n rho^{n+l+1} has rational coefficients, solves the radial equation, and |a_n| <= (2|eta| + 1)^n/n!",
        tuple(checks),
    )
    _THEOREMS["coulomb_waves"] = theorem
    return theorem


THEOREMS = {"coulomb_weyl": coulomb_weyl, "coulomb_waves": coulomb_waves}
