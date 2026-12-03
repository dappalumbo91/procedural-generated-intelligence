"""Checking the classical steps that measure.py, hclosure.py, discharge.py and expreal.py cited.

The base.  Everything here is built on the Riemann calculus on compact intervals and boxes: the fundamental theorem,
linear substitution and the product rule, linearity and monotonicity, iterated integrals, differentiation under the
integral sign and the integral of a uniform limit.  That base was cited; it is now checked in pgi.math.riemann for
the integrands used here (power series with majorants, 1/(1 + u^2), polynomials), as midpoint integrals with moduli
that agree with the termwise series integrals of interval_gauss_series.  Integrals over R are improper Riemann integrals, limits of
integrals over [-R, R], and every one used here has a checked tail envelope.

Gaussian integral.  A(x) = int_0^x du/(1 + u^2) has the termwise series sum (-1)^n x^{2n+1}/(2n+1) with remainder
at most x^{2N+1}/(2N+1) on 0 <= x <= 1 (geometric identity, checked), so trans._atan_inv brackets A(1/n).  The
addition law A(a) + A(x) = A((a + x)/(1 - a x)) for a x < 1 is a checked rational identity between derivatives,
and three exact instances give Machin's A(1) = 4 A(1/5) - A(1/239); so the kernel's pi = 16 atan(1/5) - 4 atan(1/239)
is 4 A(1).  Laplace's function F(t) = G(t)^2 + H(t), G(t) = int_0^t e^{-x^2}, H(t) = int_0^1 e^{-t^2 (1+u^2)}/(1+u^2) du,
has F' = 0 (checked: the derivative under the integral, the substitution s = t u, exp_add), F(0) = A(1) = pi/4 and
0 <= H(t) <= e^{-t^2}; so G(t)^2 lies in [pi/4 - e^{-t^2}, pi/4] and int_R e^{-x^2} = sqrt(pi), with the kernel's pi.

Series exchange.  For the concrete series the earlier slices exchange with an integral over R (the width series of
hclosure and discharge, squared; the shift series e^{2cx - x^2}; the Fourier series e^{iky - y^2}), a checked
envelope V with sum_l |u_l| <= V, a checked Gaussian tail for V over |x| > R, and the uniform exp tail on [-R, R]
give |int_R sum_l u_l - sum_{l <= N} int_R u_l| <= 2 R rho_N + 2 int_{|x|>R} V, certified in exact rationals for
any eps > 0.  That replaces Tonelli for these series.  The same envelope argument reduces Fubini over
R x [c, d] x [c, d] in the Riemann-sum step to the compact base.

Mixed difference.  Minkowski's integral inequality in the Riemann-sum step is replaced by the fundamental theorem
on a rectangle: <g_y - g_a, g_z - g_b> = sqrt(pi/beta) (G(y - z) - G(y - b) - G(a - z) + G(a - b)), G(t) = e^{-beta t^2/4},
is sqrt(pi/beta) times the integral of -G''(u - v) over [a, y] x [b, z], and |G''| <= beta/2 is checked.
"""

from __future__ import annotations

from pgi.math.expreal import _qabs, _qadd, _qle, _qmul, _qsub, exp_enclose, exp_partial, exp_start, exp_tail
from pgi.math.induct import K, R, UniformTheorem, V, _derive, _poly_zero, _rat_equal, _require, add, mul, radd, rdiv, rmul, rsub, sub
from pgi.math.kernel import KernelError, NotExact
from pgi.math.poly import MPoly
from pgi.math.rational import Ratio

BASE = None  # the Riemann base is checked in pgi.math.riemann, no longer cited

RIEMANN = (
    "the Riemann calculus on compact intervals and boxes for these integrands (the fundamental theorem, linear substitution, the product"
    " rule, linearity, monotonicity, iterated integrals, differentiation under the integral, the integral of a uniform limit) is checked"
    " in pgi.math.riemann (riemann_base)"
)


def _riemann_checked() -> str:
    from pgi.math.riemann import riemann_base

    riemann_base()
    return RIEMANN

_THEOREMS: dict[str, UniformTheorem] = {}


def _q(n: int, d: int = 1) -> Ratio:
    from pgi.math.continuum import _q as cq

    return cq(n, d)


def _qpow(a: Ratio, n: int) -> Ratio:
    return _q(a.num**n, a.den**n)


def _qinv(a: Ratio) -> Ratio:
    if a.num == 0:
        raise NotExact("division by zero")
    return _q(a.den, a.num) if a.num > 0 else _q(-a.den, -a.num)


def _nonneg_coeffs(poly: MPoly) -> bool:
    """True when every coefficient is >= 0: then poly >= 0 wherever every variable is >= 0."""
    return all(coeff.num >= 0 for _m, coeff in poly.terms)


# ---------------------------------------------------------------------------
# Rational bounds: e^{-t} <= 1/E_n(t), Gaussian tails over [R, oo)
# ---------------------------------------------------------------------------

def exp_neg_upper(t: Ratio) -> Ratio:
    """A rational upper bound on e^{-t}, t >= 0: 1/E_n(t), since e^t >= E_n(t) (nonnegative series)."""
    if t.num < 0:
        raise NotExact("this bound takes t >= 0")
    n = exp_start(t) + 4
    return _qinv(exp_partial(t, n))


def gauss_tail(j: int, gamma: Ratio, r: Ratio) -> Ratio:
    """T_j >= int_R^oo x^j e^{-gamma x^2} dx, R > 0, gamma > 0: T_0 = e/(2 gamma R), T_1 = e/(2 gamma), T_j = R^{j-1} e/(2 gamma) + (j-1)/(2 gamma) T_{j-2}."""
    if gamma.num <= 0 or r.num <= 0:
        raise NotExact("a Gaussian tail needs gamma > 0 and R > 0")
    if j < 0:
        raise NotExact("a negative power is not admitted")
    e = exp_neg_upper(_qmul(gamma, _qmul(r, r)))
    two_g = _qmul(_q(2), gamma)
    if j == 0:
        return _qmul(e, _qinv(_qmul(two_g, r)))
    if j == 1:
        return _qmul(e, _qinv(two_g))
    head = _qmul(_qmul(_qpow(r, j - 1), e), _qinv(two_g))
    return _qadd(head, _qmul(_q(j - 1, 1), _qmul(_qinv(two_g), gauss_tail(j - 2, gamma, r))))


def gauss_tail_steps() -> list[str]:
    checks = []
    x, j, Q, E, g, Rr = V("x"), V("j"), V("Q"), V("E"), V("g"), V("R")  # Q = x^{j-1}, E = e^{-g x^2}
    dQ = rdiv(mul(sub(j, K(1)), Q), x)
    dE = mul(K(-2), g, x, E)
    deriv = rmul(rdiv(K(-1), mul(K(2), g)), radd(rmul(dQ, E), R(mul(Q, dE))))
    want = rsub(R(mul(x, Q, E)), rdiv(mul(sub(j, K(1)), Q, E), mul(K(2), g, x)))
    checks.append(
        _rat_equal(
            deriv,
            want,
            "d/dx (-x^{j-1} e^{-g x^2}/(2g)) = x^j e^{-g x^2} - (j-1)/(2g) x^{j-2} e^{-g x^2}, given g > 0 and x >= R > 0 (the divisors 2g and x are nonzero)",
        )
    )
    checks.append(
        _rat_equal(
            rmul(rdiv(K(-1), mul(K(2), g)), R(mul(K(-2), g, x, E))),
            R(mul(x, E)),
            "d/dx (-e^{-g x^2}/(2g)) = x e^{-g x^2}, given g > 0: T_1 = e^{-g R^2}/(2g)",
        )
    )
    checks.append(
        _rat_equal(
            rsub(rdiv(mul(x, E), Rr), R(E)),
            rdiv(mul(sub(x, Rr), E), Rr),
            "(x/R) e^{-g x^2} - e^{-g x^2} = (x - R) e^{-g x^2}/R >= 0 for x >= R > 0 (R nonzero), so T_0 = T_1/R",
        )
    )
    checks.append("e^{-t} <= 1/E_n(t) for t >= 0 because every term of the exponential series is >= 0 (exp_cauchy), so each T_j is an exact rational upper bound")
    return checks


# ---------------------------------------------------------------------------
# The Gaussian integral sqrt(pi), with the kernel's Machin pi
# ---------------------------------------------------------------------------

def atan_series(x: Ratio, n: int) -> tuple[Ratio, Ratio]:
    """[S_n - r, S_n + r] containing A(x) = int_0^x du/(1+u^2), 0 <= x <= 1, r = x^{2n+1}/(2n+1)."""
    if x.num < 0 or not _qle(x, _q(1)):
        raise NotExact("the termwise arctangent bracket takes 0 <= x <= 1")
    total = _q(0)
    for k in range(n):
        term = _q(x.num ** (2 * k + 1), x.den ** (2 * k + 1) * (2 * k + 1))
        total = _qadd(total, term if k % 2 == 0 else _q(-term.num, term.den))
    r = _q(x.num ** (2 * n + 1), x.den ** (2 * n + 1) * (2 * n + 1))
    return _qsub(total, r), _qadd(total, r)


def _machin_step(a: Ratio, x: Ratio) -> Ratio:
    one_minus = _qsub(_q(1), _qmul(a, x))
    if one_minus.num <= 0:
        raise NotExact("the arctangent addition law needs a x < 1")
    return _qmul(_qadd(a, x), _qinv(one_minus))


def gauss_integral() -> UniformTheorem:
    if "gauss_integral" in _THEOREMS:
        return _THEOREMS["gauss_integral"]
    from pgi.math.expreal import exp_add, exp_positive
    from pgi.math.measure import interval_enclose
    from pgi.math.trans import _atan_inv, pi_enclosure

    exp_add()
    exp_positive()
    checks = []
    u, P = V("u"), V("P")  # P = (-u^2)^N
    one_u2 = add(K(1), mul(u, u))
    # geometric: sum_{n<N} (-u^2)^n = (1 - P)/(1 + u^2); one more term adds P and multiplies P by -u^2
    step = rsub(rdiv(sub(K(1), mul(K(-1), u, u, P)), one_u2), rdiv(sub(K(1), P), one_u2))
    checks.append(_rat_equal(step, R(P), "sum_{n<N} (-u^2)^n = (1 - (-u^2)^N)/(1 + u^2) by induction on N, the divisor 1 + u^2 >= 1 nonzero"))
    checks.append(
        "so 1/(1+u^2) = sum_{n<N} (-u^2)^n + (-u^2)^N/(1+u^2), and integrating over [0, x], 0 <= x <= 1:"
        " |A(x) - sum_{n<N} (-1)^n x^{2n+1}/(2n+1)| <= x^{2N+1}/(2N+1)"
    )
    for n in (5, 239):
        lo, hi = _atan_inv(n)
        k = 0
        while True:
            mlo, mhi = atan_series(_q(1, n), k)
            if mlo == lo and mhi == hi:
                break
            k += 1
            if k > 400:
                raise KernelError("the kernel's arctangent bracket was not the termwise bracket")
        checks.append(f"trans._atan_inv({n}) is exactly the termwise bracket of A(1/{n}) at N = {k}")
    a, x = V("a"), V("x")
    den = sub(K(1), mul(a, x))
    g = rdiv(add(a, x), den)
    dg = rdiv(add(den, mul(a, add(a, x))), mul(den, den))  # quotient rule
    lhs = rdiv(dg, radd(R(K(1)), rmul(g, g)))
    checks.append(
        _rat_equal(
            lhs,
            rdiv(K(1), add(K(1), mul(x, x))),
            "g = (a + x)/(1 - a x): g'/(1 + g^2) = 1/(1 + x^2), given 1 - a x != 0, with 1 + x^2 >= 1 and 1 + a^2 >= 1 nonzero;"
            " so A(a) + A(x) = A(g(x)) along 0 <= x with a x < 1 (equal at x = 0, equal derivatives)",
        )
    )
    s1 = _machin_step(_q(1, 5), _q(1, 5))
    s2 = _machin_step(s1, s1)
    s3 = _machin_step(_q(1), _q(1, 239))
    checks.append(_require(s1 == _q(5, 12), "A(1/5) + A(1/5) = A(5/12), (1/5)(1/5) < 1"))
    checks.append(_require(s2 == _q(120, 119), "A(5/12) + A(5/12) = A(120/119), (5/12)^2 < 1"))
    checks.append(_require(s3 == _q(120, 119), "A(1) + A(1/239) = A(120/119), 1/239 < 1"))
    checks.append("so A(1) = 4 A(1/5) - A(1/239), and the kernel's pi = 16 atan(1/5) - 4 atan(1/239) (Machin, trans.pi_enclosure) is 4 A(1)")
    t, E1, E2, Gv = V("t"), V("E1"), V("E2"), V("G")  # E1 = e^{-t^2}, E2 = e^{-t^2 u^2}, G = G(t)
    checks.append(
        _poly_zero(
            sub(mul(K(-1), t, t, one_u2), add(mul(K(-1), t, t), mul(K(-1), t, t, u, u))),
            "-t^2 (1 + u^2) = -t^2 - t^2 u^2, so e^{-t^2 (1+u^2)} = E1 E2 by exp_add",
        )
    )
    dt = _derive(mul(E1, E2), {"E1": mul(K(-2), t, E1), "E2": mul(K(-2), t, u, u, E2)})
    checks.append(
        _rat_equal(
            rdiv(dt, one_u2),
            R(mul(K(-2), t, E1, E2)),
            "d/dt [e^{-t^2 (1+u^2)}/(1 + u^2)] = -2 t e^{-t^2 (1+u^2)}, cancelling 1 + u^2 >= 1 (nonzero for every real u)",
        )
    )
    checks.append(
        _poly_zero(
            sub(mul(t, t, u, u), mul(mul(t, u), mul(t, u))),
            "(t u)^2 = t^2 u^2: d/du G(t u) = t e^{-t^2 u^2}, so int_0^1 t E2 du = G(t) (substitution s = t u by the chain rule)",
        )
    )
    Fp = add(mul(K(2), Gv, E1), mul(K(-2), E1, Gv))  # (G^2)' + H' = 2 G e^{-t^2} - 2 e^{-t^2} G
    checks.append(_poly_zero(Fp, "F'(t) = 2 G(t) e^{-t^2} + H'(t) = 2 G e^{-t^2} - 2 e^{-t^2} G = 0"))
    checks.append("F(0) = G(0)^2 + A(1) = pi/4, so G(t)^2 + H(t) = pi/4 for every t >= 0")
    checks.append(
        "0 <= H(t) <= e^{-t^2} int_0^1 du/(1+u^2) <= e^{-t^2}, since 0 < e^{-t^2 u^2} <= 1 (exp_positive, exp_add); so pi/4 - e^{-t^2} <= G(t)^2 <= pi/4,"
        " G increases, int_0^oo e^{-x^2} = sqrt(pi)/2, and int_R e^{-x^2} = sqrt(pi) by x -> -x"
    )
    checks.append("scaling y = x/sqrt(beta) (chain rule): int_R e^{-beta x^2} = sqrt(pi/beta) for beta > 0, the divisor sqrt(beta) > 0")
    # numeric tie at t = 4: G(4)^2 in [pi/4 - e^{-16}, pi/4]
    pi = pi_enclosure()
    lo, hi = interval_enclose(_q(0), _q(4), _q(2), 0, 72)
    _require(lo.num > 0, "G(4) > 0")
    checks.append(_require(_qle(_qmul(lo, lo), _qmul(_q(1, 4), pi.high)), "sample t = 4: G(4)^2 <= pi/4 against the Machin enclosure"))
    floor = _qsub(_qmul(_q(1, 4), pi.low), exp_neg_upper(_q(16)))
    checks.append(_require(_qle(floor, _qmul(hi, hi)), "and pi/4 - e^{-16} <= G(4)^2"))
    theorem = UniformTheorem(
        "gauss_integral",
        "int_R e^{-x^2} dx = sqrt(pi) with the kernel's Machin pi, and int_R e^{-beta x^2} dx = sqrt(pi/beta) for beta > 0",
        tuple(checks) + (_riemann_checked(),),
    )
    _THEOREMS["gauss_integral"] = theorem
    return theorem


# ---------------------------------------------------------------------------
# Exchanging the concrete series with an integral over R
# ---------------------------------------------------------------------------

def exchange_bound(kind: str, params: tuple, r: Ratio, n: int) -> Ratio:
    """A rational B with |int_R F - (the N-th termwise partial)| <= B for the concrete series 'width2', 'shift', 'fourier'."""
    if r.num <= 0:
        raise NotExact("a radius must be positive")
    two_r = _qmul(_q(2), r)
    if kind == "width2":
        beta, base, k, m = params
        delta = _qabs(_qsub(beta, base))
        gamma = _qsub(base, delta)
        if gamma.num <= 0:
            raise NotExact("the width series about this base has no Gaussian envelope: need |beta - base| < base")
        if n <= m:
            raise NotExact("the partial sum must pass the dropped index M")
        q = _qmul(_q(delta.num, 2 * delta.den), _qmul(r, r))
        rho = _qmul(_qpow(r, k), exp_tail(q, n))
        rk = _qpow(r, k)
        inside = _qmul(two_r, _qmul(rho, _qadd(_qmul(_q(2), rk), rho)))
        return _qadd(inside, _qmul(_q(4), gauss_tail(2 * k, gamma, r)))
    if kind == "shift2":
        beta, a, m = params
        if beta.num <= 0:
            raise NotExact("a Gaussian width must be a positive rational")
        if n <= m:
            raise NotExact("the partial sum must pass the dropped index M")
        rho = exp_tail(_qmul(_qmul(beta, _qabs(a)), r), n)
        ba2 = _qmul(beta, _qmul(a, a))
        _lo, eb = exp_enclose(ba2, exp_start(ba2) + 4)
        inside = _qmul(two_r, _qmul(rho, _qadd(_qmul(_q(2), eb), rho)))
        return _qadd(inside, _tail_part(kind, params, r))
    if kind in ("shift", "fourier"):
        (c,) = params
        if kind == "fourier":
            c = _q(c.num, 2 * c.den)
        c = _qabs(c)
        q = _qmul(_qmul(_q(2), c), r)
        rho = exp_tail(q, n)
        _lo, e2c2 = exp_enclose(_qmul(_q(2), _qmul(c, c)), exp_start(_qmul(_q(2), _qmul(c, c))) + 4)
        return _qadd(_qmul(two_r, rho), _qmul(_q(4), _qmul(e2c2, gauss_tail(0, _q(1, 2), r))))
    raise NotExact(f"no exchange certificate for {kind}")


def _tail_part(kind: str, params: tuple, r: Ratio) -> Ratio:
    if kind == "width2":
        beta, base, k, _m = params
        gamma = _qsub(base, _qabs(_qsub(beta, base)))
        return _qmul(_q(4), gauss_tail(2 * k, gamma, r))
    if kind == "shift2":
        beta, a, _m = params
        b2 = _qmul(_q(2), _qmul(beta, _qmul(a, a)))
        _lo, e2 = exp_enclose(b2, exp_start(b2) + 4)
        return _qmul(_q(4), _qmul(e2, gauss_tail(0, _q(beta.num, 2 * beta.den), r)))
    (c,) = params
    if kind == "fourier":
        c = _q(c.num, 2 * c.den)
    c2 = _qmul(_q(2), _qmul(c, c))
    _lo, e2c2 = exp_enclose(c2, exp_start(c2) + 4)
    return _qmul(_q(4), _qmul(e2c2, gauss_tail(0, _q(1, 2), r)))


def exchange_certificate(kind: str, params: tuple, eps: Ratio, budget: int = 2000) -> tuple[Ratio, int]:
    """(R, N), R doubling from 1, with exchange_bound(kind, params, R, N) <= eps; open past the work budget."""
    if eps.num <= 0:
        raise NotExact("a tolerance for a certificate must be a positive rational")
    half = _q(eps.num, 2 * eps.den)
    r = _q(1)
    for _ in range(12):
        if _qle(_tail_part(kind, params, r), half):
            n = _start_n(kind, params, r)
            while n < budget:
                if _qle(exchange_bound(kind, params, r, n), eps):
                    return r, n
                n += 1 if n < 64 else 8
            break
        r = _qmul(r, _q(2))
    raise NotExact("no exchange certificate within the work budget; left open")


def _start_n(kind: str, params: tuple, r: Ratio) -> int:
    if kind == "width2":
        beta, base, k, m = params
        delta = _qabs(_qsub(beta, base))
        return max(m + 1, exp_start(_qmul(_q(delta.num, 2 * delta.den), _qmul(r, r))))
    if kind == "shift2":
        beta, a, m = params
        return max(m + 1, exp_start(_qmul(_qmul(beta, _qabs(a)), r)))
    (c,) = params
    if kind == "fourier":
        c = _q(c.num, 2 * c.den)
    return exp_start(_qmul(_qmul(_q(2), _qabs(c)), r))


def series_exchange() -> UniformTheorem:
    if "series_exchange" in _THEOREMS:
        return _THEOREMS["series_exchange"]
    from pgi.math.expreal import exp_cauchy

    exp_cauchy()
    checks = list(gauss_tail_steps())
    x, c, xx = V("x"), V("c"), V("X")  # X = |x|, c >= 0 stands for |c|
    checks.append(
        _poly_zero(
            sub(add(mul(K(2), c, c), mul(K(1, 2), xx, xx), mul(K(-2), c, xx)), mul(K(1, 2), sub(xx, mul(K(2), c)), sub(xx, mul(K(2), c)))),
            "2c^2 + |x|^2/2 - 2|c||x| = (|x| - 2|c|)^2/2 >= 0: sum_l |2cx|^l/l! e^{-x^2} = e^{2|c||x| - x^2} <= e^{2c^2} e^{-x^2/2}",
        )
    )
    bb, aa = V("bb"), V("aa")  # beta > 0, |a|
    checks.append(
        _poly_zero(
            sub(add(mul(bb, aa, aa), mul(K(1, 4), bb, xx, xx), mul(K(-1), bb, aa, xx)), mul(bb, sub(aa, mul(K(1, 2), xx)), sub(aa, mul(K(1, 2), xx)))),
            "beta a^2 + beta |x|^2/4 - beta |a||x| = beta (|a| - |x|/2)^2 >= 0: the shift series of hclosure has envelope e^{beta a^2} e^{-beta x^2/4}",
        )
    )
    b, bs, dl = V("b"), V("bs"), V("dl")  # beta, base, |delta|
    checks.append(
        _poly_zero(
            sub(add(mul(K(-1, 2), bs, xx, xx), mul(K(1, 2), dl, xx, xx)), mul(K(-1, 2), sub(bs, dl), xx, xx)),
            "sum_m |d_m| |x|^{k+2m} e^{-base x^2/2} = |x|^k e^{-(base - |delta|) x^2/2}, d_m = (-delta/2)^m/m!: a Gaussian envelope when |delta| < base",
        )
    )
    A, B, rho = V("A"), V("B"), V("rho")
    checks.append(
        _poly_zero(
            sub(sub(mul(A, A), mul(B, B)), mul(sub(A, B), add(A, B))),
            "A^2 - B^2 = (A - B)(A + B): on [-R, R] the squared tail series differs from its N-th square by at most rho_N (2 R^k + rho_N)",
        )
    )
    checks.append(
        "on [-R, R] the dropped terms are at most R^k exp_tail(|delta| R^2/2, N) (width), exp_tail(beta |a| R, N) (hclosure shift) or exp_tail(2|c| R, N) (shift, Fourier) by exp_cauchy;"
        " outside, the function and every partial sum lie under the envelope, so |int_R F - sum_{l<=N} int_R u_l| <= 2 R rho_N + 2 int_{|x|>R} V"
    )
    samples = (
        ("width2", (_q(1, 2), _q(1), 1, 0), _q(1, 100), "hclosure width beta = 1/2, k = 1, M = 0"),
        ("width2", (_q(3), _q(9, 4), 0, 1), _q(1, 100), "discharge base 3 beta/4 at beta = 3, k = 0, M = 1"),
        ("shift2", (_q(3, 2), _q(1, 2), 0), _q(1, 100), "hclosure shift beta = 3/2, a = 1/2, M = 0"),
        ("shift", (_q(3, 2),), _q(1, 100), "translation c = 3/2"),
        ("fourier", (_q(2),), _q(1, 100), "Fourier k = 2"),
    )
    for kind, params, eps, label in samples:
        r, n = exchange_certificate(kind, params, eps)
        checks.append(f"{label}: R = {r.num}, N = {n} certify the exchange within {eps.num}/{eps.den}")
    checks.append("the search ends for every eps > 0: e^{-g R^2} <= (j+1)!/(g R^2)^{j+1} (one series term), so each T_j(g, R) tends to 0 as R grows, and exp_tail(., N) tends to 0 as N grows (exp_cauchy)")
    theorem = UniformTheorem(
        "series_exchange",
        "for the width and shift series of hclosure and discharge (squared), and the shift and Fourier series of e^{-x^2}-class integrands: int_R sum_l u_l = sum_l int_R u_l, with a checked (R, N) for every eps > 0",
        tuple(checks) + (_riemann_checked(),),
    )
    _THEOREMS["series_exchange"] = theorem
    return theorem


def gauss_fourier() -> UniformTheorem:
    if "gauss_fourier" in _THEOREMS:
        return _THEOREMS["gauss_fourier"]
    gauss_integral()
    series_exchange()
    checks = []
    C2, W, P, L = V("C2"), V("W"), V("P"), V("L")  # c^{2l}, (2l-1)!!, 2^l, l!, symbolic in c
    lhs = rdiv(mul(P, P, C2, W), mul(P, W, P, L))
    checks.append(
        _rat_equal(lhs, rdiv(C2, L), "(2c)^{2l} (2l-1)!!/(2^l (2l)!) = c^{2l}/l! for symbolic c, given (2l-1)!!, 2^l, l! >= 1 nonzero; at c = i k/2, (i k)^{2l} M_{2l}/(2l)! = sqrt(pi) (-k^2/4)^l/l!")
    )
    checks.append("odd moments of e^{-y^2} vanish, so the N-th termwise integral of e^{i k y - y^2} is sqrt(pi) E_{floor(N/2)}(-k^2/4)")
    for kv in (_q(2), _q(-1, 2), _q(3)):
        u = _q(-kv.num * kv.num, 4 * kv.den * kv.den)
        m = exp_start(u) + 6
        lo, hi = exp_enclose(u, m)
        part = exp_partial(u, m)
        tail = exp_tail(u, m)
        _require(_qle(_qsub(lo, tail), part) and _qle(part, _qadd(hi, tail)), f"k = {kv}: E_M(-k^2/4) within the tail of e^{{-k^2/4}}")
        checks.append(f"k = {kv.num}/{kv.den}, M = {m}: the partial integrals bracket sqrt(pi) e^{{-k^2/4}} within sqrt(pi) exp_tail")
    theorem = UniformTheorem(
        "gauss_fourier",
        "k rational: int_R e^{-y^2 + i k y} dy = sqrt(pi) e^{-k^2/4}, as the limit of the termwise integrals, with error at most sqrt(pi) exp_tail(k^2/4, M)",
        tuple(checks) + (_riemann_checked(),),
    )
    _THEOREMS["gauss_fourier"] = theorem
    return theorem


# ---------------------------------------------------------------------------
# The mixed-difference bound that replaces Minkowski in the Riemann-sum step
# ---------------------------------------------------------------------------

def ftc_mixed() -> UniformTheorem:
    if "ftc_mixed" in _THEOREMS:
        return _THEOREMS["ftc_mixed"]
    gauss_integral()
    series_exchange()
    checks = []
    u, v, b, E = V("u"), V("v"), V("b"), V("E")  # E = G(u - v) = e^{-b (u-v)^2/4}
    w = sub(u, v)
    rules_u = {"E": mul(K(-1, 2), b, w, E), "u": K(1)}
    rules_v = {"E": mul(K(1, 2), b, w, E), "v": K(1)}
    first = _derive(E, rules_u)
    mixed = _derive(first, rules_v)
    gpp = mul(sub(mul(K(1, 4), b, b, w, w), mul(K(1, 2), b)), E)  # G''(t) = (b^2 t^2/4 - b/2) G(t)
    checks.append(_poly_zero(add(mixed, gpp), "d/du d/dv G(u - v) = -G''(u - v), G'' = (beta^2 t^2/4 - beta/2) G, G(t) = e^{-beta t^2/4}"))
    s = V("s")  # s = beta t^2/4 >= 0
    checks.append(_require(_subst_s(b), "with s = beta t^2/4: G'' = (beta/2)(2s - 1) e^{-s}"))
    e2 = add(K(1), s, mul(K(1, 2), s, s))  # e^s >= 1 + s + s^2/2 for s >= 0
    checks.append(
        _poly_zero(
            sub(sub(e2, sub(mul(K(2), s), K(1))), add(mul(K(1, 2), sub(s, K(1)), sub(s, K(1))), K(3, 2))),
            "1 + s + s^2/2 - (2s - 1) = (s - 1)^2/2 + 3/2 > 0",
        )
    )
    checks.append(_require(_nonneg_coeffs(sub(e2, sub(K(1), mul(K(2), s)))), "1 + s + s^2/2 - (1 - 2s) = 3s + s^2/2 >= 0 for s >= 0"))
    checks.append("e^s >= 1 + s + s^2/2 for s >= 0 (nonnegative series), so |2s - 1| e^{-s} <= 1 and |G''| <= beta/2 everywhere")
    checks.append(
        "fundamental theorem on [a, y] x [b, z]: G(y-z) - G(y-b) - G(a-z) + G(a-b) = -int int G''(u - v) du dv, so its size is at most (beta/2) |y - a| |z - b|"
    )
    checks.append(
        "<g_y - g_a, g_z - g_b> = sqrt(pi/beta) (G(y-z) - G(y-b) - G(a-z) + G(a-b)) from <g_y, g_z> = sqrt(pi/beta) G(y - z) (gauss_integral, gauss_translation)"
    )
    checks.append(
        "||g_beta - T_J||^2 = kappa^2 sum_{j,l} int_{cell j} int_{cell l} <g_y - g_{y_j}, g_z - g_{y_l}> dy dz: Fubini over R x cell x cell reduces to the compact base"
        " because |g_y(x) - g_{y_j}(x)| <= 2 e^{-beta dist(x, [c,d])^2/2} uniformly in y, whose tail is the checked T_0"
    )
    tail = _qmul(_q(8), gauss_tail(0, _q(1), _q(8)))
    checks.append(_require(_qle(tail, _q(1, 10**6)), "sample beta = 1, dist > 8: the uniform x-tail 2 * 4 T_0(beta, 8) of the cell integrand is under 10^{-6}"))
    sv, p, Lv, h = V("s"), V("p"), V("L"), V("h")  # sqrt(beta), sqrt(pi)
    kappa2 = rdiv(mul(sv, sv), mul(K(2), p, p))
    bound = rmul(rmul(kappa2, mul(Lv, Lv)), rmul(rdiv(p, sv), rdiv(mul(sv, sv, h, h), K(8))))
    checks.append(
        _rat_equal(
            bound,
            rdiv(mul(Lv, Lv, sv, sv, sv, h, h), mul(K(16), p)),
            "kappa^2 (J h)^2 sqrt(pi/beta) (beta/2) (h/2)^2 = L^2 beta^{3/2} h^2/(16 sqrt(pi)), given sqrt(beta) > 0 and sqrt(pi) > 0 (pi > 3, Machin)",
        )
    )
    theorem = UniformTheorem(
        "ftc_mixed",
        "||g_beta - T_J||^2 <= (d - c)^2 beta^{3/2} h^2/(16 sqrt(pi)) by the mixed-difference bound |G''| <= beta/2, without Minkowski's integral inequality",
        tuple(checks) + (_riemann_checked(),),
    )
    _THEOREMS["ftc_mixed"] = theorem
    return theorem


def _subst_s(b: MPoly) -> bool:
    """(beta^2 t^2/4 - beta/2) = (beta/2)(2 s - 1) at s = beta t^2/4."""
    from pgi.math.induct import _subst

    t, s = V("t"), V("s")
    left = sub(mul(K(1, 4), b, b, t, t), mul(K(1, 2), b))
    right = _subst(mul(mul(K(1, 2), b), sub(mul(K(2), s), K(1))), "s", mul(K(1, 4), b, t, t))
    from pgi.math.poly import mpoly_eq

    return mpoly_eq(left, right)


THEOREMS = {
    "gauss_integral": gauss_integral,
    "series_exchange": series_exchange,
    "gauss_fourier": gauss_fourier,
    "ftc_mixed": ftc_mixed,
}
