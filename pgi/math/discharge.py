"""Checking steps that measure.py and hclosure.py cited: a combined rate for wide Gaussians, and translation of the Gaussian.

Wide Gaussians.  hclosure gives a checked rate for x^k e^{-beta x^2/2} only when 0 < beta < 2; for beta >= 2 it
used closedness of the closure.  Here the width series is taken about a base width beta' instead of 1:
    x^k e^{-beta x^2/2} = sum_m (-delta/2)^m/m! x^{k+2m} e^{-beta' x^2/2},  delta = beta - beta',
with tail t_l = |delta|^l (2k+2l-1)!!/(l! (2 beta')^{k+l}) times sqrt(pi/beta'), ratio rho (l + k + 1/2)/(l + 1), rho =
|delta|/beta'.  With beta' = 3 beta/4 (rho = 1/3, beta' >= 3/2 so sqrt(pi/beta') <= sqrt(pi)) the terms are approximated
again, recursively, until the width falls under 2, where hclosure's rate about width 1 finishes.  The composite
bound 2 A + 2 (M + 1) sum_m d_m^2 eps_m (parallelogram and Cauchy-Schwarz) is certified leaf by leaf in exact
rationals, so every width beta > 0 now has a checked rate, and closedness is no longer needed.

Translation.  The integral of e^{-(x-c)^2}, as the limit of the integrals of e^{-c^2} sum_{m <= M} (2cx)^m/m! e^{-x^2},
is e^{-c^2} sqrt(pi) E_M(c^2) after the moments of e^{-x^2}, which tends to sqrt(pi) with error at most
sqrt(pi) exp_tail(c^2, M).  So translation invariance of the Gaussian integral is checked through the exponential
series.  That the integral of the series is the sum of the termwise integrals is checked in pgi.math.exchange
(series_exchange), on the compact Riemann base cited there.
"""

from __future__ import annotations

from math import factorial

from pgi.math.expreal import _qabs, _qadd, _qle, _qmul, _qsub, exp_enclose, exp_partial, exp_start, exp_tail
from pgi.math.induct import K, UniformTheorem, V, _poly_zero, _rat_equal, _require, add, mul, rdiv, rmul, sub
from pgi.math.kernel import NotExact
from pgi.math.rational import Ratio


def _q(n: int, d: int = 1) -> Ratio:
    from pgi.math.continuum import _q as cq

    return cq(n, d)


def _dfact(j: int) -> int:
    acc = 1
    for i in range(j):
        acc *= 2 * i + 1
    return acc


def base_start(beta: Ratio, base: Ratio, k: int) -> int:
    delta = _qabs(_qsub(beta, base))
    rho = _q(delta.num * base.den, delta.den * base.num)
    if base.num <= 0 or not _qle(rho, _q(1)) or rho == _q(1):
        raise NotExact("the base width must satisfy |beta - base| < base")
    half = _q(rho.den + rho.num, 2 * rho.den)
    big = 0
    while not _qle(_qmul(rho, _q(2 * (big + k) + 1, 2)), _qmul(half, _q(big + 1))):
        big += 1
    return big


def base_tail(beta: Ratio, base: Ratio, k: int, m: int) -> Ratio:
    """A rational r with ||x^k e^{-beta x^2/2} - S_M||^2 <= r sqrt(pi), S_M built from x^{k+2j} e^{-base x^2/2}, base >= 1."""
    if not _qle(_q(1), base):
        raise NotExact("this certificate takes a base width of at least 1")
    big = 2 * m + 2
    if big < base_start(beta, base, k):
        raise NotExact("the base series modulus starts later for this power")
    delta = _qabs(_qsub(beta, base))
    rho = _q(delta.num * base.den, delta.den * base.num)
    t = _q(delta.num**big * _dfact(k + big) * base.den ** (k + big), delta.den**big * factorial(big) * (2 * base.num) ** (k + big))
    return _qmul(_qmul(_q(2), t), _q(rho.den, rho.den - rho.num))


def wide_certificate(beta: Ratio, k: int, eps: Ratio, budget: list[int] | None = None) -> int:
    """Certify ||x^k e^{-beta x^2/2} - T||^2 <= eps sqrt(pi) for some T in the Hermite span; returns the number of leaves."""
    if budget is None:
        budget = [20000]
    budget[0] -= 1
    if budget[0] < 0:
        raise NotExact("this wide-width certificate exceeded its work budget")
    if beta.num <= 0 or eps.num <= 0:
        raise NotExact("a positive width and tolerance are needed")
    if _qle(beta, _q(2)) and beta != _q(2):
        m = 0
        while True:
            try:
                if _qle(base_tail(beta, _q(1), k, m), eps):
                    return 1
            except NotExact:
                pass
            m += 1
    base = _qmul(beta, _q(3, 4))
    half = _qmul(eps, _q(1, 4))  # 2A <= eps/2
    m = 0
    while True:
        try:
            if _qle(base_tail(beta, base, k, m), half):
                break
        except NotExact:
            pass
        m += 1
    delta = _qsub(beta, base)
    leaves = 0
    for j in range(m + 1):
        d = _q(delta.num**j, (2 * delta.den) ** j * factorial(j))
        d2 = _qmul(d, d)
        if d2.num == 0:
            continue
        sub_eps = _q(eps.num * d2.den, eps.den * d2.num * 4 * (m + 1) * (m + 1))
        leaves += wide_certificate(base, k + 2 * j, sub_eps, budget)
    return leaves


_THEOREMS: dict[str, UniformTheorem] = {}


def wide_rate() -> UniformTheorem:
    if "wide_rate" in _THEOREMS:
        return _THEOREMS["wide_rate"]
    from pgi.math.hclosure import width_series

    width_series()
    checks = []
    l, k, dl, b = V("l"), V("k"), V("dl"), V("b")  # dl = |delta|, b = base width
    ratio = rdiv(mul(dl, add(mul(K(2), k), mul(K(2), l), K(1))), mul(add(l, K(1)), K(2), b))
    target = rmul(rdiv(dl, b), rdiv(add(l, k, K(1, 2)), add(l, K(1))))
    checks.append(_rat_equal(ratio, target, "about a base width b: t_{l+1}/t_l = (|delta|/b)(l + k + 1/2)/(l + 1)"))
    beta = V("beta")
    base = mul(K(3, 4), beta)
    checks.append(_rat_equal(rdiv(sub(beta, base), base), rdiv(K(1), K(3)), "base 3 beta/4 gives rho = 1/3 for every beta"))
    checks.append("composite: ||f - T||^2 <= 2 A + 2 (M + 1) sum_m d_m^2 eps_m with eps_m = eps/(4 (M + 1)^2 d_m^2), so the total is at most eps")
    for bv, kv, ev in ((_q(5, 2), 0, _q(1, 10)), (_q(3), 1, _q(1, 10)), (_q(9, 4), 2, _q(1, 5))):
        leaves = wide_certificate(bv, kv, ev)
        checks.append(f"certified beta = {bv.num}/{bv.den}, k = {kv}, eps = {ev.num}/{ev.den} with {leaves} exact leaf bounds")
    theorem = UniformTheorem(
        "wide_rate",
        "beta > 0 rational, k >= 0, eps > 0: a T in the Hermite span with ||x^k e^{-beta x^2/2} - T||^2 <= eps sqrt(pi) is certified in exact rationals",
        tuple(checks),
    )
    _THEOREMS["wide_rate"] = theorem
    return theorem


def gauss_translation() -> UniformTheorem:
    if "gauss_translation" in _THEOREMS:
        return _THEOREMS["gauss_translation"]
    from pgi.math.expreal import exp_add

    exp_add()
    checks = []
    C2, W, P, L = V("C2"), V("W"), V("P"), V("L")  # c^{2l}, (2l-1)!!, 2^l, l!
    lhs = rdiv(mul(P, P, C2, W), mul(P, W, P, L))  # (2c)^{2l} M_{2l}/(2l)! with M_{2l} = W/P sqrt(pi), (2l)! = W P L
    checks.append(_rat_equal(lhs, rdiv(C2, L), "(2c)^{2l}/(2l)! * (2l-1)!!/2^l = c^{2l}/l!, from (2l)! = (2l-1)!! 2^l l!"))
    x, c = V("x"), V("c")
    checks.append(_poly_zero(sub(mul(sub(x, c), sub(x, c)), add(mul(x, x), mul(K(-2), c, x), mul(c, c))), "-(x - c)^2 = -c^2 + 2cx - x^2"))
    checks.append("so the M-th partial integral is e^{-c^2} sqrt(pi) E_M(c^2), within sqrt(pi) exp_tail(c^2, M) of sqrt(pi) by exp_add and exp_cauchy")
    for cv in (_q(3, 2), _q(-2), _q(1, 3)):
        u = _qmul(cv, cv)
        m = exp_start(u) + 8
        lo, hi = exp_enclose(_q(-u.num, u.den), m)
        part = exp_partial(u, m)
        _require(_qle(_qmul(lo, part), _q(1)), f"c = {cv}: e^{{-c^2}} E_M(c^2) <= 1")
        _require(_qle(_q(1), _qmul(hi, _qadd(part, exp_tail(u, m)))), f"c = {cv}: and 1 <= e^{{-c^2}} (E_M(c^2) + tail)")
        checks.append(f"c = {cv.num}/{cv.den}, M = {m}: the partial integral brackets sqrt(pi) within the exp tail")
    theorem = UniformTheorem(
        "gauss_translation",
        "c rational: int e^{-(x-c)^2} dx = sqrt(pi), as the limit of the integrals of the exponential series, with error at most sqrt(pi) exp_tail(c^2, M)",
        tuple(checks),
    )
    _THEOREMS["gauss_translation"] = theorem
    return theorem


THEOREMS = {"wide_rate": wide_rate, "gauss_translation": gauss_translation}
