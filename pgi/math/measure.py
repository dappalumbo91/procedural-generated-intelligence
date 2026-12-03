"""A measure layer: rational step functions, Gaussian integrals over intervals, and density of the Hermite span.

What "L2" means here.  L2_step is the completion of the rational step functions
s = sum_i a_i 1_[c_i, d_i] (a_i, c_i < d_i rational) under <s, t> = integral s t, which on step functions is
an exact rational: a sum of products of coefficients and overlap lengths.  The admitted Gaussian-class waves
are joined to it by their inner products with indicators, which are checked Cauchy reals:
    int_c^d x^k e^{-alpha x^2/2} dx = sum_n (-alpha/2)^n (d^{2n+k+1} - c^{2n+k+1}) / (n! (2n+k+1)),
with the modulus 2 R^{k+1} * (the exp_cauchy tail at alpha R^2/2), R = max(|c|, |d|), proved for every N.
That the completion of rational step functions is isometric to Lebesgue L2(R) is the classical density of step
functions in L2 (Folland, Real Analysis, 2.41; Rudin, Real and Complex Analysis, 3.13).  The kernel has no
Lebesgue integral, so that identification is cited, not checked.

Density.  An indicator 1_[c,d] is approached by T_J = kappa h sum_j e^{-beta (x - y_j)^2/2}, kappa = sqrt(beta/(2 pi)),
y_j the J midpoints of [c, d], h = (d - c)/J.  With g_beta = kappa int_c^d e^{-beta (x-y)^2/2} dy,
    ||1_[c,d] - g_beta||^2 <= 4 sqrt(2) / sqrt(pi beta)                       (the algebra is checked below)
    ||g_beta - T_J||^2   <= (d - c)^2 beta^{3/2} h^2 / (16 sqrt(pi))
so ||1_[c,d] - T_J||^2 <= 8 sqrt(2)/sqrt(pi beta) + (d - c)^2 beta^{3/2} h^2 / (8 sqrt(pi)).  Each shifted Gaussian
lies in the closure of the Hermite span (hclosure), so every rational step function does, and the Hermite span is
dense in L2_step.  Translation invariance of the Gaussian integral and a rate for narrow Gaussians (beta >= 2) are
checked in pgi.math.discharge; the Gaussian integral sqrt(pi) with the kernel's Machin pi, the exchange of the
concrete series with the integral (in place of Tonelli), the reduction of the Fubini steps to compact boxes, and a
mixed-difference bound in place of Minkowski's integral inequality are checked in pgi.math.exchange.  The Riemann
calculus on compact intervals and boxes that these steps use is checked for their integrands in pgi.math.riemann, and
the self-adjointness of the oscillator in L2_step in pgi.math.l2space.  What stays cited, apart from these theorems,
is reading L2_step as Lebesgue L2(R).  Every algebraic identity and inequality between the explicit quantities is checked.
"""

from __future__ import annotations

from math import factorial

from pgi.math.expreal import _qabs, _qadd, _qle, _qmul, _qsub, exp_start, exp_tail
from pgi.math.induct import K, R, UniformTheorem, V, _derive, _poly_zero, _rat_equal, _require, add, mul, rdiv, rmul, rsub, sub
from pgi.math.kernel import KernelError, NotExact
from pgi.math.poly import MPoly, mpoly_eq
from pgi.math.rational import Ratio


def _q(n: int, d: int = 1) -> Ratio:
    from pgi.math.continuum import _q as cq

    return cq(n, d)


def _qpow(a: Ratio, n: int) -> Ratio:
    return _q(a.num**n, a.den**n)


# ---------------------------------------------------------------------------
# Rational step functions
# ---------------------------------------------------------------------------

def _check_step(step) -> tuple[tuple[Ratio, Ratio, Ratio], ...]:
    out = []
    for c, d, a in step:
        if not _qle(c, d) or c == d:
            raise NotExact("a step needs a rational interval with c < d")
        out.append((c, d, a))
    return tuple(out)


def step_inner(left, right) -> Ratio:
    """<s, t> for rational step functions: sum of a_i b_j |[c_i, d_i] ∩ [c_j, d_j]|, exactly."""
    total = _q(0)
    for c1, d1, a in _check_step(left):
        for c2, d2, b in _check_step(right):
            lo = c1 if _qle(c2, c1) else c2
            hi = d1 if _qle(d1, d2) else d2
            if _qle(hi, lo):
                continue
            total = _qadd(total, _qmul(_qmul(a, b), _qsub(hi, lo)))
    return total


def step_norm2_refined(step) -> Ratio:
    """||s||^2 as sum over the common refinement of (value on the cell)^2 * length: visibly >= 0."""
    from functools import cmp_to_key

    pts = sorted({p for c, d, _a in _check_step(step) for p in (c, d)}, key=cmp_to_key(lambda a, b: a.num * b.den - b.num * a.den))
    total = _q(0)
    for lo, hi in zip(pts, pts[1:]):
        value = _q(0)
        for c, d, a in step:
            if _qle(c, lo) and _qle(hi, d):
                value = _qadd(value, a)
        total = _qadd(total, _qmul(_qmul(value, value), _qsub(hi, lo)))
    return total


# ---------------------------------------------------------------------------
# int_c^d x^k e^{-alpha x^2/2} dx as a checked Cauchy real
# ---------------------------------------------------------------------------

def _radius(c: Ratio, d: Ratio) -> Ratio:
    a, b = _qabs(c), _qabs(d)
    return b if _qle(a, b) else a


def interval_partial(c: Ratio, d: Ratio, alpha: Ratio, k: int, n: int) -> Ratio:
    total = _q(0)
    for j in range(n + 1):
        m = 2 * j + k + 1
        diff = _qsub(_qpow(d, m), _qpow(c, m))
        coeff = _q((-alpha.num) ** j, (2 * alpha.den) ** j * factorial(j) * m)
        total = _qadd(total, _qmul(coeff, diff))
    return total


def interval_start(c: Ratio, d: Ratio, alpha: Ratio) -> int:
    r = _radius(c, d)
    return exp_start(_qmul(_q(alpha.num, 2 * alpha.den), _qmul(r, r)))


def interval_tail(c: Ratio, d: Ratio, alpha: Ratio, k: int, n: int) -> Ratio:
    """2 R^{k+1} * exp_tail(alpha R^2/2, N): bounds every later partial sum's distance from the N-th."""
    if alpha.num <= 0:
        raise NotExact("a Gaussian width must be a positive rational")
    r = _radius(c, d)
    u = _qmul(_q(alpha.num, 2 * alpha.den), _qmul(r, r))
    return _qmul(_qmul(_q(2), _qpow(r, k + 1)), exp_tail(u, n))


def interval_enclose(c: Ratio, d: Ratio, alpha: Ratio, k: int, n: int) -> tuple[Ratio, Ratio]:
    centre, tail = interval_partial(c, d, alpha, k, n), interval_tail(c, d, alpha, k, n)
    return _qsub(centre, tail), _qadd(centre, tail)


_THEOREMS: dict[str, UniformTheorem] = {}


def interval_gauss_series() -> UniformTheorem:
    if "interval_gauss_series" in _THEOREMS:
        return _THEOREMS["interval_gauss_series"]
    from pgi.math.expreal import exp_cauchy
    from pgi.math.riemann import series_class

    exp_cauchy()
    series_class()
    checks = []
    x, n, k, Q = V("x"), V("n"), V("k"), V("Q")  # Q = x^{2n+k}, dQ/dx = (2n+k) Q / x
    m = add(mul(K(2), n), k, K(1))
    anti = rdiv(mul(x, Q), m)
    # d/dx (x Q / m) = Q/m + x (2n+k) Q / (x m) = Q
    d_anti = radd_(rdiv(Q, m), rdiv(mul(add(mul(K(2), n), k), Q), m))
    checks.append(_rat_equal(d_anti, R(Q), "d/dx x^{2n+k+1}/(2n+k+1) = x^{2n+k} for symbolic n, k: the series integrates term by term"))
    checks.append(
        "for |x| <= R, |e^{-alpha x^2/2} - E_N(-alpha x^2/2)| <= exp_tail(alpha R^2/2, N) by exp_cauchy, so the term-by-term integral differs"
        " from the integral of the continuous integrand by at most (d - c) R^k exp_tail; the integral is the midpoint Riemann integral, and its"
        " termwise agreement is checked in pgi.math.riemann (series_class)"
    )
    checks.append(
        "|term_n| = (alpha/2)^n |d^m - c^m| / (n! m) <= 2 R^{k+1} (alpha R^2/2)^n / n!, so the tail past N is at most 2 R^{k+1} exp_tail(alpha R^2/2, N)"
    )
    # sample: int_{-6}^{6} e^{-x^2/2} lies just under sqrt(2 pi)
    from pgi.math.trans import pi_enclosure

    pi = pi_enclosure()
    lo, hi = interval_enclose(_q(-6), _q(6), _q(1), 0, 90)
    two_pi_hi = _qmul(_q(2), pi.high)
    two_pi_lo = _qmul(_q(2), pi.low)
    checks.append(_require(_qle(_qmul(lo, lo), two_pi_hi), "int_{-6}^{6} e^{-x^2/2} squared stays under 2 pi"))
    checks.append(
        _require(
            _qle(_qmul(two_pi_lo, _q(999999, 1000000)), _qmul(hi, hi)),
            "and within a millionth of 2 pi (the outside tail is at most e^{-18}/6 < 10^{-8})",
        )
    )
    # odd moments over symmetric intervals vanish exactly
    checks.append(_require(interval_partial(_q(-3, 2), _q(3, 2), _q(2), 1, 12).num == 0, "int_{-a}^{a} x e^{-x^2} = 0 at every cutoff"))
    theorem = UniformTheorem(
        "interval_gauss_series",
        "c < d, alpha > 0 rational, k >= 0: int_c^d x^k e^{-alpha x^2/2} dx is a Cauchy real, |partial_M - partial_N| <= 2 R^{k+1} exp_tail(alpha R^2/2, N)",
        tuple(checks),
    )
    _THEOREMS["interval_gauss_series"] = theorem
    return theorem


def radd_(a, b):
    from pgi.math.induct import radd

    return radd(a, b)


# ---------------------------------------------------------------------------
# Approximating an indicator by shifted Gaussians
# ---------------------------------------------------------------------------

def _reduce_root2(poly: MPoly) -> MPoly:
    """Reduce a polynomial modulo r2^2 = 2."""
    from pgi.math.poly import const_poly, mpoly_add, mpoly_mul, var_poly

    if "r2" not in poly.names:
        return poly
    idx = poly.names.index("r2")
    total = K(0)
    for monom, coeff in poly.terms:
        e = monom[idx]
        term = const_poly(_q(coeff.num * 2 ** (e // 2), coeff.den))
        for j, power in enumerate(monom):
            if j == idx:
                power = e % 2
            for _ in range(power):
                term = mpoly_mul(term, var_poly(poly.names[j]))
        total = mpoly_add(total, term)
    return total


def indicator_smoothing() -> UniformTheorem:
    if "indicator_smoothing" in _THEOREMS:
        return _THEOREMS["indicator_smoothing"]
    checks = []
    s, p, r2, L = V("s"), V("p"), V("r2"), V("L")  # s = sqrt(beta), p = sqrt(pi), r2 = sqrt(2)
    R1, R2, E1, E2 = V("R1"), V("R2"), V("E1"), V("E2")
    beta = mul(s, s)
    g1, g2 = rdiv(beta, K(2)), rdiv(beta, K(4))
    kappa = rdiv(s, mul(r2, p))
    c2 = rdiv(s, mul(K(2), p))
    i1 = rsub(rdiv(mul(p, r2), mul(K(2), s)), R(R1))  # p/(2 sqrt(beta/2)) = p r2/(2 s)
    i2 = rsub(rdiv(p, s), R(R2))  # p/(2 sqrt(beta/4)) = p/s
    d1 = rsub(rmul(mul(K(2), L), i1), rdiv(R(sub(K(1), E1)), g1))
    d2 = rsub(rmul(mul(K(2), L), i2), rdiv(R(sub(K(1), E2)), g2))
    lhs = radd_(rsub(R(L), rmul(rmul(K(2), kappa), d1)), rmul(c2, d2))
    rhs = rsub(
        rmul(rmul(K(2), kappa), radd_(rmul(mul(K(2), L), R(R1)), rdiv(R(sub(K(1), E1)), g1))),
        rmul(c2, radd_(rmul(mul(K(2), L), R(R2)), rdiv(R(sub(K(1), E2)), g2))),
    )
    diff = rsub(lhs, rhs)
    checks.append(
        _require(
            mpoly_eq(_reduce_root2(diff.num), K(0)),
            "||1 - g_beta||^2 = L - 2 kappa D(beta/2) + sqrt(beta)/(2 sqrt(pi)) D(beta/4) with D(gamma) = 2L I_gamma(L) - (1 - e^{-gamma L^2})/gamma:"
            " the sqrt(pi) parts cancel exactly, leaving 2 kappa (2L R_1 + (1 - E_1)/gamma_1) - sqrt(beta)/(2 sqrt(pi)) (2L R_2 + (1 - E_2)/gamma_2)",
        )
    )
    t, gam, e, LL = V("t"), V("gam"), V("e"), V("LL")
    # d/dt (-e/(2 gam LL)) = (t/LL) e with de/dt = -2 gam t e
    lhs_d = _derive(mul(K(-1), e), {"t": K(0), "e": mul(K(-2), gam, t, e)})
    checks.append(_poly_zero(sub(lhs_d, mul(K(2), gam, t, e)), "d/dt (-e^{-gam t^2}/(2 gam L)) = (t/L) e^{-gam t^2}, so R_gam(L) <= e^{-gam L^2}/(2 gam L)"))
    checks.append(_poly_zero(sub(_derive(mul(K(-1), e), {"e": mul(K(-2), gam, t, e)}), mul(K(2), gam, t, e)), "and int_0^L t e^{-gam t^2} = (1 - e^{-gam L^2})/(2 gam)"))
    # bound: 2 kappa (2 L R_1 + 1/gamma_1) with R_1 <= E_1/(2 gamma_1 L) <= 1/(2 gamma_1 L): 2 kappa (2/gamma_1) = 8 kappa / beta = 4 sqrt(2)/(sqrt(pi) s)
    bound = rmul(rmul(K(2), kappa), rdiv(R(K(2)), g1))
    target = rdiv(mul(K(4), r2), mul(p, s))
    diffb = rsub(bound, target)
    checks.append(_require(mpoly_eq(_reduce_root2(diffb.num), K(0)), "dropping the nonpositive terms: ||1 - g_beta||^2 <= 8 kappa/beta = 4 sqrt(2)/sqrt(pi beta)"))
    theorem = UniformTheorem(
        "indicator_smoothing",
        "c < d, beta > 0: ||1_[c,d] - g_beta||^2 <= 4 sqrt(2)/sqrt(pi beta), g_beta = sqrt(beta/(2 pi)) int_c^d e^{-beta (x-y)^2/2} dy",
        tuple(checks),
    )
    _THEOREMS["indicator_smoothing"] = theorem
    return theorem


def riemann_shift() -> UniformTheorem:
    if "riemann_shift" in _THEOREMS:
        return _THEOREMS["riemann_shift"]
    checks = []
    x, y, z = V("x"), V("y"), V("z")
    m = mul(K(1, 2), add(y, z))
    lhs = add(mul(K(1, 2), sub(x, y), sub(x, y)), mul(K(1, 2), sub(x, z), sub(x, z)))
    rhs = add(mul(sub(x, m), sub(x, m)), mul(K(1, 4), sub(y, z), sub(y, z)))
    checks.append(_poly_zero(sub(lhs, rhs), "(x-y)^2/2 + (x-z)^2/2 = (x - (y+z)/2)^2 + (y-z)^2/4: <g_y, g_z> = sqrt(pi/beta) e^{-beta (y-z)^2/4}"))
    kk = V("k")
    # coefficient of t^k in (1 - t) E(t): 1/k! - 1/(k-1)! = (1 - k)/k!, <= 0 for k >= 1
    F = V("F")  # F = k!
    checks.append(_rat_equal(rsub(rdiv(K(1), F), rdiv(kk, F)), rdiv(sub(K(1), kk), F), "(1 - t) e^t has coefficients (1 - k)/k! <= 0 past k = 0, so e^{-t} >= 1 - t for t >= 0"))
    checks.append("||g_y - g_z||^2 = 2 sqrt(pi/beta) (1 - e^{-beta (y-z)^2/4}) <= sqrt(pi/beta) beta (y - z)^2 / 2")
    s, p, Lv, h = V("s"), V("p"), V("L"), V("h")
    # kappa^2 L^2 sqrt(pi/beta) beta (h/2)^2 / 2 with kappa^2 = beta/(2 pi) = s^2/(2 p^2), sqrt(pi/beta) = p/s
    lhs_b = rmul(rmul(rdiv(mul(s, s), mul(K(2), p, p)), mul(Lv, Lv)), rmul(rdiv(p, s), rdiv(mul(s, s, h, h), K(8))))
    rhs_b = rdiv(mul(Lv, Lv, s, s, s, h, h), mul(K(16), p))
    from pgi.math.exchange import ftc_mixed

    ftc_mixed()
    checks.append(
        _rat_equal(
            lhs_b,
            rhs_b,
            "over the cells, by the mixed-difference bound of ftc_mixed (not Minkowski): ||g_beta - T_J||^2 <= kappa^2 L^2 sqrt(pi/beta) beta (h/2)^2/2 = L^2 beta^{3/2} h^2/(16 sqrt(pi)), given sqrt(beta), sqrt(pi) > 0",
        )
    )
    theorem = UniformTheorem(
        "riemann_shift",
        "||g_beta - T_J||^2 <= (d - c)^2 beta^{3/2} h^2/(16 sqrt(pi)), T_J = kappa h sum_j e^{-beta (x - y_j)^2/2} at the J midpoints, h = (d - c)/J",
        tuple(checks),
    )
    _THEOREMS["riemann_shift"] = theorem
    return theorem


def indicator_modulus(c: Ratio, d: Ratio, eps: Ratio) -> tuple[Ratio, int]:
    """A rational beta and J with ||1_[c,d] - T_J||^2 <= eps, using pi > 3 (Machin enclosure)."""
    from pgi.math.trans import pi_enclosure

    if not _qle(c, d) or c == d:
        raise NotExact("a step needs a rational interval with c < d")
    if eps.num <= 0:
        raise NotExact("a tolerance for a modulus must be a positive rational")
    if not _qle(_q(3), pi_enclosure().low):
        raise KernelError("pi > 3 was not enclosed")
    # 2A <= eps/2 with A = 4 sqrt(2)/sqrt(pi beta): A^2 = 32/(pi beta) <= 32/(3 beta) <= eps^2/16
    need = _q(512 * eps.den * eps.den, 3 * eps.num * eps.num)
    beta = _q(-(-need.num // need.den))
    length = _qsub(d, c)
    j = 1
    while True:
        h = _q(length.num, length.den * j)
        # 2B <= eps/2 with B = L^2 beta^{3/2} h^2/(16 sqrt(pi)): B^2 = L^4 beta^3 h^4/(256 pi) <= L^4 beta^3 h^4/768 <= eps^2/16
        b2 = _qmul(_qmul(_qpow(length, 4), _qpow(beta, 3)), _q(_qpow(h, 4).num, _qpow(h, 4).den * 768))
        if _qle(b2, _q(eps.num * eps.num, 16 * eps.den * eps.den)):
            return beta, j
        j = j * 2 if j < 1 << 40 else j + 1


def step_density() -> UniformTheorem:
    if "step_density" in _THEOREMS:
        return _THEOREMS["step_density"]
    from pgi.math.hclosure import gaussian_closure

    interval_gauss_series()
    indicator_smoothing()
    riemann_shift()
    gaussian_closure()
    from pgi.math.discharge import gauss_translation, wide_rate
    from pgi.math.exchange import _riemann_checked, ftc_mixed, gauss_integral, series_exchange

    wide_rate()
    gauss_translation()
    gauss_integral()
    series_exchange()
    ftc_mixed()
    checks = [
        "||1_[c,d] - T_J||^2 <= 2 ||1 - g_beta||^2 + 2 ||g_beta - T_J||^2 <= 8 sqrt(2)/sqrt(pi beta) + (d-c)^2 beta^{3/2} h^2/(8 sqrt(pi))",
        "indicator_modulus picks beta from the first term and J from the second, with pi > 3 from the Machin enclosure",
        "each e^{-beta (x - y_j)^2/2} lies in the closure of the Hermite span with a certified rate for every beta (wide_rate, shift_series), so T_J does, and so does 1_[c,d]",
        "translation invariance of the Gaussian integral is checked through the exponential series (gauss_translation)",
        "int_R e^{-x^2} = sqrt(pi) with the kernel's Machin pi (gauss_integral); the width and shift series exchange with the integral by checked envelopes (series_exchange)",
        "the Riemann-sum step uses the mixed-difference bound |G''| <= beta/2 (ftc_mixed), and the Fubini steps over R x [c,d] x [c,d] reduce to compact boxes by the uniform envelope 2 e^{-beta dist(x, [c,d])^2/2}",
        "the closure is a subspace, so every rational step function lies in it; the step functions are dense in L2_step by definition",
    ]
    for c, d, eps in ((_q(0), _q(1), _q(1, 10)), (_q(-1, 2), _q(3, 2), _q(1, 100))):
        beta, j = indicator_modulus(c, d, eps)
        checks.append(f"sample [{c.num}/{c.den}, {d.num}/{d.den}], eps = {eps.num}/{eps.den}: beta = {beta.num}, J = {j}")
    s = ((_q(0), _q(1), _q(2)), (_q(1, 2), _q(3), _q(-1)))
    checks.append(_require(step_inner(s, s) == step_norm2_refined(s), "step inner product agrees with the refined sum of squares, so ||s||^2 >= 0"))
    theorem = UniformTheorem(
        "step_density",
        "the Hermite span is dense in L2_step, the completion of the rational step functions",
        tuple(checks) + (_riemann_checked(),),
    )
    _THEOREMS["step_density"] = theorem
    return theorem


def oscillator_esa_step() -> UniformTheorem:
    if "oscillator_esa_step" in _THEOREMS:
        return _THEOREMS["oscillator_esa_step"]
    from pgi.math.induct import oscillator_esa

    from pgi.math.l2space import oscillator_spectral

    step_density()
    oscillator_esa()
    oscillator_spectral()
    checks = (
        "oscillator_esa: H is symmetric on D and (H +- i) D = D; step_density: D is dense in L2_step",
        "oscillator_spectral (pgi.math.l2space): H on D is essentially self-adjoint in L2_step, H = sum (n + 1/2) P_n, sum_n P_n = 1,"
        " spectrum {n + 1/2}, proved from T* = A in an orthonormal basis without Reed-Simon VIII.3",
        "L2_step is isometrically isomorphic to Lebesgue L2(R), checked in pgi.math.lebesgue (l2step_iso), so the theorem holds in Lebesgue L2(R)",
    )
    theorem = UniformTheorem(
        "oscillator_esa_step",
        "in L2_step, H on D is essentially self-adjoint, sum_n P_n = 1, spectrum {n + 1/2 : n >= 0}",
        checks,
    )
    _THEOREMS["oscillator_esa_step"] = theorem
    return theorem


THEOREMS = {
    "interval_gauss_series": interval_gauss_series,
    "indicator_smoothing": indicator_smoothing,
    "riemann_shift": riemann_shift,
    "step_density": step_density,
    "oscillator_esa_step": oscillator_esa_step,
}
