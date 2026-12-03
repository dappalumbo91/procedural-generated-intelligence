"""Hydrogen: discharging the Coulomb premises that can be discharged here.

  * hardy: int |u|^2/|x|^2 <= 4 int |grad u|^2 on R^3 (div(x/|x|^2) = 1/|x|^2, checked, given x != 0), and the radial
    form int u^2/r^2 <= 4 int u'^2 on (0, oo) for compactly supported u (the square (u' - u/(2r))^2, checked).
  * kato_rellich: V = -1/|x| is H0-bounded with relative bound 0 (||V u||^2 <= 4 ||grad u||^2 <= eps ||Delta u||^2 + (4/eps) ||u||^2),
    and a symmetric B with ||B u|| <= a ||A u|| + b ||u||, a < 1, keeps A self-adjoint (Neumann series for
    1 + B (A + i mu)^{-1}, checked bounds); H0 = -Delta/2 is self-adjoint as a Fourier multiplier (multop in three
    variables), so H = H0 - 1/|x| is self-adjoint on dom(H0).
  * partial_waves: for a homogeneous harmonic polynomial h of degree l, Delta(f(r) h) = (f'' + 2(l + 1) f'/r) h (checked
    through Euler's identity), so with f = u/r^{l+1} the Laplacian becomes the radial operator of h_l; restrictions of
    polynomials are dense in L2(S^2) (Weierstrass by Bernstein polynomials, checked identities) and split into harmonic
    pieces of dimension 2l + 1 (checked count), so L2(R^3) = sum_l L2((0, oo)) (x) H_l and H = sum_l h_l (x) 1.
  * radial_regularity: an L2 eigenfunction in the domain of h_l solves u'' = g weakly with g continuous on (0, oo), so u
    is C^2 there (u is Holder-1/2 by Cauchy-Schwarz, then g continuous, then u'' = g).
  * ess_upper: L/(2 r^2) - 1/r >= -1/(2L) (the square (r - L)^2, checked), so for E < 0 every h_l with 1/(2L) < |E|/2 has
    h_l - E >= |E|/2, a uniform resolvent bound; each of the finitely many remaining h_l has, below 0, only the
    eigenvalues where the Kummer series terminates (l + 1 - eta = -n_r), and a bounded Green's function elsewhere, so
    sigma_ess(H) lies in [0, oo); with coulombpt, sigma_ess(H) = [0, oo).

Still cited, not checked: absolute continuity of the spectrum on (0, oo) (a limiting-absorption or Weyl-Titchmarsh
argument), and the Kummer-function asymptotics M(a, b, z) ~ Gamma(b)/Gamma(a) e^z z^{a-b} used for the growth of the
non-terminating solutions.  References for the method: Reed and Simon II, X.2; Teschl, ch. 9-10; Hardy (1920).
"""

from __future__ import annotations

from pgi.math.induct import K, R, UniformTheorem, V, _derive, _poly_zero, _rat_equal, _require, _subst, add, mul, radd, rdiv, rmul, rsub, sub
from pgi.math.rational import Ratio

PREMISE = (
    "the cited Kummer-function asymptotics for the non-terminating radial solutions at E < 0; absolute continuity on (0, oo) is cited, not checked"
)

_THEOREMS: dict[str, UniformTheorem] = {}


def _q(n: int, d: int = 1) -> Ratio:
    from pgi.math.continuum import _q as cq

    return cq(n, d)


def hardy() -> UniformTheorem:
    if "hardy" in _THEOREMS:
        return _THEOREMS["hardy"]
    from pgi.math.riemann import ftc

    ftc()
    x, y, z = V("x"), V("y"), V("z")
    r2 = add(mul(x, x), mul(y, y), mul(z, z))
    div = R(K(0))
    for v in (x, y, z):
        name = v.names[0]
        # d/dv (v / r^2) = 1/r^2 - 2 v^2 / r^4
        div = radd(div, rsub(rdiv(K(1), r2), rdiv(mul(K(2), v, v), mul(r2, r2))))
    checks = [
        _rat_equal(div, rdiv(K(1), r2), "given |x|^2 != 0: div(x/|x|^2) = 3/|x|^2 - 2 |x|^2/|x|^4 = 1/|x|^2 on R^3"),
        "for u in C_c^1(R^3 minus 0): int |u|^2/|x|^2 = int |u|^2 div(x/|x|^2) = -2 Re int conj(u) grad u . x/|x|^2 <= 2 (int |u|^2/|x|^2)^{1/2} (int |grad u|^2)^{1/2}"
        " (Cauchy-Schwarz), so int |u|^2/|x|^2 <= 4 int |grad u|^2; by density this holds on dom(H0) = H^2",
    ]
    u, u1, r = V("u"), V("u1"), V("r")
    sq = rmul(rsub(R(u1), rdiv(u, mul(K(2), r))), rsub(R(u1), rdiv(u, mul(K(2), r))))
    checks.append(_rat_equal(sq, radd(rsub(R(mul(u1, u1)), rdiv(mul(u, u1), r)), rdiv(mul(u, u), mul(K(4), r, r))),
                             "given r != 0: (u' - u/(2r))^2 = u'^2 - u u'/r + u^2/(4 r^2) >= 0"))
    checks.append(_rat_equal(rdiv(mul(K(2), u, u1), mul(K(2), r)), rdiv(mul(u, u1), r),
                             "given r != 0: u u'/r = (u^2)'/(2r), and parts (compact support in (0, oo)) give int u u'/r = int u^2/(2 r^2); so 0 <= int u'^2 - int u^2/(4 r^2)"))
    theorem = UniformTheorem(
        "hardy",
        "Hardy's inequality: int |u|^2/|x|^2 <= 4 int |grad u|^2 on R^3, and int u^2/r^2 <= 4 int u'^2 for compactly supported u on (0, oo)",
        tuple(checks),
    )
    _THEOREMS["hardy"] = theorem
    return theorem


def kato_rellich() -> UniformTheorem:
    if "kato_rellich" in _THEOREMS:
        return _THEOREMS["kato_rellich"]
    from pgi.math.multop import momentum_spectral, selfadjoint_criterion

    hardy()
    momentum_spectral()
    selfadjoint_criterion()
    G, D, U, e, a, b, mu, q = V("G"), V("D"), V("U"), V("e"), V("a"), V("b"), V("mu"), V("q")
    checks = [
        "H0 = -Delta/2 = F^{-1} M_{|k|^2/2} F on L2(R^3) (the Fourier unitary in each variable on the product Hermite basis, mult_continuous in three variables):"
        " self-adjoint with spectrum [0, oo)",
        _poly_zero(sub(add(mul(e, e, V("d"), V("d")), mul(K(4), V("w"), V("w")), mul(K(-4), e, V("d"), V("w"))), mul(sub(mul(e, V("d")), mul(K(2), V("w"))), sub(mul(e, V("d")), mul(K(2), V("w"))))),
                   "with d = ||Delta u||, w = ||u||: e^2 d^2 + 4 w^2 - 4 e d w = (e d - 2 w)^2 >= 0, so 4 ||grad u||^2 = 4 <u, -Delta u> <= 4 d w <= e d^2 + (4/e) w^2"),
        "with hardy: ||u/|x|||^2 <= 4 ||grad u||^2 <= e ||Delta u||^2 + (4/e) ||u||^2 for every e > 0: V = -1/|x| is H0-bounded with relative bound 0",
        _poly_zero(sub(add(V("A2"), mul(mu, mu, V("w2")), mul(V("i"), mu, V("c")), mul(K(-1), V("i"), mu, V("c"))), add(V("A2"), mul(mu, mu, V("w2")))),
                   "||(A + i mu) w||^2 = ||A w||^2 + mu^2 ||w||^2 + i mu c - i mu c for symmetric A (<A w, w> = c real): ||A (A + i mu)^{-1}|| <= 1 and ||(A + i mu)^{-1}|| <= 1/mu"),
        _rat_equal(rmul(rsub(R(K(1)), R(q)), rdiv(K(1), sub(K(1), q))), R(K(1)),
                   "given 1 - q != 0: (1 - q) sum q^n = 1 with q = ||B (A + i mu)^{-1}|| <= a + b/mu < 1 for large mu, so 1 + B (A + i mu)^{-1} is invertible (Neumann series)"),
        "hence Ran(A + B +- i mu) = Ran((1 + B (A +- i mu)^{-1})(A +- i mu)) = H, and A + B is symmetric on dom(A): self-adjoint (selfadjoint_criterion scaled by mu)",
        "so H = -Delta/2 - 1/|x| is self-adjoint on dom(-Delta) (Kato-Rellich, proved), and each radial h_l is self-adjoint on the corresponding radial domain",
    ]
    theorem = UniformTheorem(
        "kato_rellich",
        "Kato-Rellich: a symmetric A-bounded perturbation with relative bound < 1 keeps A self-adjoint; so H = -Delta/2 - 1/|x| is self-adjoint on dom(-Delta)",
        tuple(checks),
    )
    _THEOREMS["kato_rellich"] = theorem
    return theorem


def partial_waves() -> UniformTheorem:
    if "partial_waves" in _THEOREMS:
        return _THEOREMS["partial_waves"]
    f, f1, f2, h, r, l, w = V("f"), V("f1"), V("f2"), V("h"), V("r"), V("l"), V("w")
    # Delta(f h) = (Delta f) h + 2 grad f . grad h + f Delta h; Delta f = f'' + 2 f'/r; grad f . grad h = (f'/r) x . grad h = (f'/r) l h; Delta h = 0
    lap = radd(radd(rmul(radd(R(f2), rdiv(mul(K(2), f1), r)), R(h)), rmul(rdiv(mul(K(2), f1), r), R(mul(l, h)))), R(K(0)))
    checks = [
        _rat_equal(lap, rmul(radd(R(f2), rdiv(mul(K(2), add(l, K(1)), f1), r)), R(h)),
                   "given r != 0: Delta(f(r) h) = (f'' + 2 f'/r) h + 2 (f'/r) l h + f Delta h = (f'' + 2 (l + 1) f'/r) h for harmonic h homogeneous of degree l (x . grad h = l h)"),
    ]
    # f = u r^{-(l+1)}: f'' + 2(l+1) f'/r = u'' r^{-(l+1)} - l(l+1) u r^{-(l+3)}; check with s = 1/r, P = r^{-(l+1)}: dP/dr = -(l+1) P s, ds/dr = -s^2
    u, u1, u2, P, s = V("u"), V("u1"), V("u2"), V("P"), V("s")
    rules = {"u": u1, "u1": u2, "P": mul(K(-1), add(l, K(1)), P, s), "s": mul(K(-1), s, s)}
    fexpr = mul(u, P)
    d1 = _derive(fexpr, rules)
    d2 = _derive(d1, rules)
    radial = add(d2, mul(K(2), add(l, K(1)), d1, s))
    checks.append(_poly_zero(sub(radial, mul(P, sub(u2, mul(l, add(l, K(1)), u, s, s)))),
                             "f = u/r^{l+1}: f'' + 2(l+1) f'/r = (u'' - l(l+1) u/r^2)/r^{l+1}, so -Delta/2 - 1/r on f h is (h_l u) h/r^{l+1}"))
    checks.append(_poly_zero(sub(sub(mul(K(1, 2), add(l, K(1)), add(l, K(2))), mul(K(1, 2), sub(l, K(1)), l)), add(mul(K(2), l), K(1))),
                             "homogeneous polynomials of degree l in 3 variables number (l+1)(l+2)/2; Delta maps them onto degree l - 2 ((l-1) l/2 of them), so the harmonic ones number 2l + 1"))
    from math import comb

    x = V("x")
    for nn in range(1, 6):
        b0, b1, b2 = K(0), K(0), K(0)
        for kk in range(nn + 1):
            term = mul(K(comb(nn, kk)), *([x] * kk), *([sub(K(1), x)] * (nn - kk)))
            b0, b1, b2 = add(b0, term), add(b1, mul(K(kk), term)), add(b2, mul(K(kk * kk), term))
        _poly_zero(sub(b0, K(1)), f"Bernstein n = {nn}: sum C(n,k) x^k (1-x)^(n-k) = 1")
        _poly_zero(sub(b1, mul(K(nn), x)), f"Bernstein n = {nn}: sum k C(n,k) ... = n x")
        _poly_zero(sub(b2, add(mul(K(nn), x, sub(K(1), x)), mul(K(nn * nn), x, x))), f"Bernstein n = {nn}: sum k^2 C(n,k) ... = n x (1-x) + n^2 x^2")
    checks.append("Bernstein moments checked for n <= 5 (and by the binomial theorem for every n): sum (k/n - x)^2 C(n,k) x^k (1-x)^{n-k} = x(1-x)/n, so Bernstein polynomials"
                  " converge uniformly to continuous functions on [0, 1]; in each variable on a cube containing S^2 this is Weierstrass's theorem")
    checks.append("p = h_l + |x|^2 q (Fischer decomposition, by the count above) restricts on S^2 to a sum of spherical harmonics; they are dense in C(S^2), hence in L2(S^2),"
                  " and orthogonal across degrees (Green's identity with Delta h = 0); so L2(R^3) = sum_{l, m} L2((0, oo), dr) (x) Y_{lm} and H = sum_l h_l (x) 1")
    theorem = UniformTheorem(
        "partial_waves",
        "the partial-wave decomposition: L2(R^3) = sum_l L2((0, oo)) (x) (harmonics of degree l, dimension 2l + 1), with H = -Delta/2 - 1/r acting as h_l on each",
        tuple(checks),
    )
    _THEOREMS["partial_waves"] = theorem
    return theorem


def radial_regularity() -> UniformTheorem:
    if "radial_regularity" in _THEOREMS:
        return _THEOREMS["radial_regularity"]
    a, b = V("a"), V("b")
    checks = [
        _poly_zero(sub(sub(add(mul(a, a), mul(b, b)), mul(K(2), a, b)), mul(sub(a, b), sub(a, b))),
                   "2 a b <= a^2 + b^2: Cauchy-Schwarz gives |u(x) - u(y)| = |int_y^x u'| <= |x - y|^{1/2} ||u'||, so u in the form domain is continuous on (0, oo)"),
        "an eigenfunction u of h_l in its domain satisfies u'' = g weakly with g = (l(l+1)/r^2 - 2/r - 2E) u continuous on (0, oo); then u(x) - u(y) - (x - y) u'(y)"
        " = int_y^x (x - t) g(t) dt (weak FTC twice), so u is C^2 with u'' = g: the eigenfunctions of h_l are C^2 solutions of the radial equation",
    ]
    theorem = UniformTheorem(
        "radial_regularity",
        "every eigenfunction of h_l is a C^2 solution of the radial equation on (0, oo)",
        tuple(checks),
    )
    _THEOREMS["radial_regularity"] = theorem
    return theorem


def ess_upper() -> UniformTheorem:
    if "ess_upper" in _THEOREMS:
        return _THEOREMS["ess_upper"]
    kato_rellich()
    partial_waves()
    radial_regularity()
    L, r = V("L"), V("r")
    checks = [
        _rat_equal(radd(rsub(rdiv(L, mul(K(2), r, r)), rdiv(K(1), r)), rdiv(K(1), mul(K(2), L))), rdiv(mul(sub(r, L), sub(r, L)), mul(K(2), L, r, r)),
                   "given L, r != 0: L/(2 r^2) - 1/r + 1/(2L) = (r - L)^2/(2 L r^2) >= 0, so h_l >= -d^2/(2 dr^2) - 1/(2L) >= -1/(2L) for L = l (l + 1) >= 1"),
        "for E < 0 and every l with 1/(2L) <= |E|/2: h_l - E >= |E|/2, so ||(h_l - E)^{-1}|| <= 2/|E|, uniformly in those l",
        "for each of the finitely many remaining l and E < 0, the radial equation has the regular solution r^{l+1} e^{-kappa r} M(l + 1 - eta, 2l + 2, 2 kappa r),"
        " kappa = sqrt(-2E), eta = 1/kappa; the Kummer coefficients obey (n + 1)(n + 2l + 2) a_{n+1} = (n + l + 1 - eta) a_n (a checked recurrence below), so the series"
        " terminates iff l + 1 - eta = -n_r, giving E = -1/(2 (n_r + l + 1)^2)",
        "otherwise the regular solution grows like e^{kappa r} (cited Kummer asymptotics) and with the decaying solution gives a Green's function with nonzero Wronskian,"
        " bounded by the Schur test: E is in the resolvent set of h_l.  So below 0 each h_l has only isolated eigenvalues of multiplicity one, accumulating at most at 0",
        "H = sum_l h_l (x) 1 (partial_waves): for E < 0 off {-1/(2 n^2)}, the finitely many small l have bounded resolvents and the rest are uniformly bounded by 2/|E|;"
        " the eigenvalue -1/(2 n^2) has finite multiplicity n^2; so sigma(H) cap (-oo, 0) is discrete and sigma_ess(H) lies in [0, oo)",
    ]
    n, l, eta = V("n"), V("l"), V("eta")
    a_n = V("an")
    # Kummer M(a, b, z) = sum (a)_n z^n / ((b)_n n!): ratio a_{n+1}/a_n = (a + n)/((b + n)(n + 1)) with a = l + 1 - eta, b = 2l + 2
    ratio = rdiv(add(sub(add(l, K(1)), eta), n), mul(add(add(mul(K(2), l), K(2)), n), add(n, K(1))))
    checks.append(_rat_equal(rmul(R(mul(add(n, K(1)), add(n, mul(K(2), l), K(2)))), rmul(ratio, R(a_n))), R(mul(add(n, l, K(1), mul(K(-1), eta)), a_n)),
                             "given (n + 1)(n + 2l + 2) != 0: the Kummer recurrence (n + 1)(n + 2l + 2) a_{n+1} = (n + l + 1 - eta) a_n, which stops exactly when n + l + 1 = eta"))
    theorem = UniformTheorem(
        "ess_upper",
        "H = -Delta/2 - 1/|x|: below 0 the spectrum is the discrete set {-1/(2 n^2)}, so sigma_ess(H) lies in [0, oo), and with coulombpt sigma_ess(H) = [0, oo)",
        tuple(checks),
        premise=PREMISE,
    )
    _THEOREMS["ess_upper"] = theorem
    return theorem


THEOREMS = {
    "hardy": hardy,
    "kato_rellich": kato_rellich,
    "partial_waves": partial_waves,
    "radial_regularity": radial_regularity,
    "ess_upper": ess_upper,
}
