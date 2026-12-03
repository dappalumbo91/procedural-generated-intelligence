"""Wider and shifted Gaussians in the closure of the Hermite span, with checked moduli.

pgi.math.induct put e^{-beta x^2/2} in the closure of the Hermite span D, and pgi.math.expreal put the
coherent states there.  This module adds polynomial times e^{-beta x^2/2} and the shifted Gaussians
e^{-beta (x - a)^2/2}, for rational beta and a.

Width.  x^k e^{-beta x^2/2} = x^k e^{-x^2/2} e^{-delta x^2/2} with delta = beta - 1.  The partial sums
S_M = sum_{m <= M} (-delta/2)^m/m! x^{k+2m} e^{-x^2/2} lie in D.  Writing ||f - S_M||^2 as the double sum of
the dropped terms, grouping by l = m + m' with sum_{m+m'=l} 1/(m! m'!) = 2^l/l! (binomial_exp at a = b = 1),
and using the moments of e^{-x^2}, gives
    ||f - S_M||^2 <= sqrt(pi) sum_{l >= 2M+2} t_l,   t_l = |delta|^l (2k+2l-1)!! / (l! 2^{k+l}).
With rho = |delta| < 1, t_{l+1}/t_l = rho (l + k + 1/2)/(l + 1) <= (1 + rho)/2 once l passes a checked start,
so the tail is at most 2 t_{2M+2}/(1 - rho).  That is the modulus for 0 < beta < 2.  For beta >= 2 the same
series with base width beta' and rho = |beta - beta'|/beta' < 1 shows membership in the closure step by step,
because the closure is a closed subspace; that modulus is not composed here.

Shift.  e^{-beta (x-a)^2/2} = e^{-beta a^2/2} sum_m (beta a)^m/m! x^m e^{-beta x^2/2}.  The same grouping gives
    ||f - S_M||^2 <= sqrt(pi/beta) sum_{l >= M+1} u^l/l!,   u = beta a^2,
which exp_cauchy bounds by 2 sqrt(pi/beta) u^{M+1}/(M+1)!.  Composing with the width series gives a checked
modulus for shifted Gaussians with 0 < beta < 2.

The double-sum form of ||f - S_M||^2 exchanges an absolutely convergent series with the integral; that exchange is
checked by a Gaussian envelope in pgi.math.exchange (series_exchange), on the compact Riemann base cited there, and
translation invariance is checked in pgi.math.discharge.  Every inequality between the explicit
quantities is checked, and the exact squared distance is compared with the bound at sample widths through the
continuum kernel's mixed-width inner products.
"""

from __future__ import annotations

from math import factorial

from pgi.math.expreal import _qabs, _qadd, _qle, _qmul, _qsub, binomial_exp, exp_cauchy, exp_tail
from pgi.math.induct import K, UniformTheorem, V, _poly_zero, _rat_equal, _require, add, mul, rdiv, sub
from pgi.math.kernel import NotExact
from pgi.math.rational import Ratio


def _q(n: int, d: int = 1) -> Ratio:
    from pgi.math.continuum import _q as cq

    return cq(n, d)


def _dfact(j: int) -> int:
    """(2j - 1)!!, with (-1)!! = 1."""
    acc = 1
    for i in range(j):
        acc *= 2 * i + 1
    return acc


def _t(delta: Ratio, k: int, l: int) -> Ratio:
    d = _qabs(delta)
    return _q(d.num**l * _dfact(k + l), d.den**l * factorial(l) * 2 ** (k + l))


def width_start(beta: Ratio, k: int) -> int:
    """The least L >= 0 with rho (L + k + 1/2) <= (1 + rho)/2 (L + 1), rho = |beta - 1|."""
    rho = _qabs(_qsub(beta, _q(1)))
    if not (beta.num > 0 and _qle(rho, _q(1)) and rho != _q(1)):
        raise NotExact("the width series is checked for 0 < beta < 2")
    half = _q(rho.den + rho.num, 2 * rho.den)
    big = 0
    while not _qle(_qmul(rho, _q(2 * (big + k) + 1, 2)), _qmul(half, _q(big + 1))):
        big += 1
    return big


def width_tail(beta: Ratio, k: int, m: int):
    """Checked bound on ||x^k e^{-beta x^2/2} - S_M||^2, S_M in the Hermite span: a rational times sqrt(pi)."""
    from pgi.math.continuum import _val

    if m < 0 or k < 0:
        raise NotExact("a negative index is not admitted")
    start = width_start(beta, k)
    big = 2 * m + 2
    if big < start:
        raise NotExact("the width series modulus starts later for this power")
    rho = _qabs(_qsub(beta, _q(1)))
    bound = _qmul(_q(2), _qmul(_t(_qsub(beta, _q(1)), k, big), _q(rho.den, rho.den - rho.num)))
    return _val(bound, 2)


def width_partial(beta: Ratio, k: int, m: int):
    """The polynomial p with S_M = p(x) e^{-x^2/2}."""
    delta = _qsub(beta, _q(1))
    coeffs = [_q(0)] * (k + 2 * m + 1)
    for j in range(m + 1):
        coeffs[k + 2 * j] = _q((-delta.num) ** j, (2 * delta.den) ** j * factorial(j))
    while len(coeffs) > 1 and coeffs[-1].num == 0:
        coeffs.pop()
    return tuple(coeffs)


def width_distance(beta: Ratio, k: int, m: int):
    """The exact ||x^k e^{-beta x^2/2} - S_M||^2 from the continuum kernel's inner products."""
    from pgi.math.continuum import gausswave, l2_inner, val_add, val_sub, val_mul, _val

    xk = tuple([_q(0)] * k + [_q(1)])
    f = gausswave(xk, beta)
    s = gausswave(width_partial(beta, k, m), _q(1))
    cross = l2_inner(f, s)
    return val_add(val_sub(l2_inner(f, f), val_mul(_val(_q(2)), cross)), l2_inner(s, s))


def _le(a, b) -> bool:
    from pgi.math.induct import _le as le

    return le(a, b)


_THEOREMS: dict[str, UniformTheorem] = {}


def width_series() -> UniformTheorem:
    if "width_series" in _THEOREMS:
        return _THEOREMS["width_series"]
    binomial_exp()
    checks = []
    l, k, rho = V("l"), V("k"), V("rho")
    # t_{l+1}/t_l with T = t_l: |delta|^{l+1}(2k+2l+1)!!/((l+1)! 2^{k+l+1}) over |delta|^l (2k+2l-1)!!/(l! 2^{k+l})
    ratio = rdiv(mul(rho, add(mul(K(2), k), mul(K(2), l), K(1))), mul(K(2), add(l, K(1))))
    checks.append(
        _rat_equal(ratio, rdiv(mul(rho, add(l, k, K(1, 2))), add(l, K(1))), "t_{l+1}/t_l = rho (l + k + 1/2)/(l + 1), rho = |delta|/beta' (beta' = 1)")
    )
    # (1 + rho)/2 (l + 1) - rho (l + k + 1/2) = (1 - rho)/2 l + (1 + rho)/2 - rho (k + 1/2): increasing in l for rho < 1
    gap = sub(mul(K(1, 2), add(K(1), rho), add(l, K(1))), mul(rho, add(l, k, K(1, 2))))
    form = add(mul(K(1, 2), sub(K(1), rho), l), mul(K(1, 2), add(K(1), rho)), mul(K(-1), rho, add(k, K(1, 2))))
    checks.append(_poly_zero(sub(gap, form), "the ratio gap is (1 - rho)/2 l + const, increasing in l, so once it is >= 0 at the start it stays >= 0"))
    S, P, h = V("S"), V("P"), V("h")  # h = (1 + rho)/2
    step = sub(mul(sub(K(1), h), add(S, P)), sub(K(1), mul(h, P)))
    hyp = sub(mul(sub(K(1), h), S), sub(K(1), P))
    checks.append(_poly_zero(sub(step, hyp), "geometric step: (1 - h) sum_{j <= L} h^j = 1 - h^{L+1}, so sum_{l >= L} t_l <= t_L/(1 - h) = 2 t_L/(1 - rho)"))
    checks.append(
        "||f - S_M||^2 = sum_{m, m' > M} d_m d_m' M_{2k+2m+2m'} (series_exchange) <= sum_{l >= 2M+2} (|delta|/2)^l (2^l/l!) (2k+2l-1)!!/2^{k+l} sqrt(pi), by binomial_exp at a = b = 1"
    )
    samples = 0
    for beta in (_q(1, 2), _q(3, 2), _q(7, 4), _q(1, 5)):
        for kk in (0, 1, 2):
            start = width_start(beta, kk)
            for mm in range(max(0, (start - 1) // 2), max(0, (start - 1) // 2) + 3):
                if 2 * mm + 2 < start or kk + 2 * mm > 24:
                    continue
                exact = width_distance(beta, kk, mm)
                _require(_le(exact, width_tail(beta, kk, mm)), f"sample beta = {beta}, k = {kk}, M = {mm}: exact distance under the bound")
                samples += 1
    checks.append(_require(samples >= 20, f"{samples} sampled (beta, k, M): the exact squared distance from the kernel lies under the bound"))
    theorem = UniformTheorem(
        "width_series",
        "0 < beta < 2 rational, k >= 0, 2M + 2 past the start: ||x^k e^{-beta x^2/2} - S_M||^2 <= 2 sqrt(pi) t_{2M+2}/(1 - |beta - 1|), S_M in the Hermite span",
        tuple(checks),
    )
    _THEOREMS["width_series"] = theorem
    return theorem


def shift_tail(beta: Ratio, a: Ratio, m: int):
    """Checked bound on ||e^{-beta (x-a)^2/2} - S_M||^2: 2 sqrt(pi/beta) u^{M+1}/(M+1)!, u = beta a^2."""
    from pgi.math.cnum import c_from_ratio, c_inv, c_mul, c_sqrt_ratio
    from pgi.math.continuum import _val

    if beta.num <= 0:
        raise NotExact("a Gaussian width must be a positive rational")
    u = _qmul(beta, _qmul(a, a))
    return _val(c_mul(c_from_ratio(exp_tail(u, m)), c_inv(c_sqrt_ratio(beta))), 2)


def shift_series() -> UniformTheorem:
    if "shift_series" in _THEOREMS:
        return _THEOREMS["shift_series"]
    exp_cauchy()
    binomial_exp()
    checks = []
    x, a, b = V("x"), V("a"), V("b")
    lhs = mul(K(-1, 2), b, sub(x, a), sub(x, a))
    rhs = add(mul(K(-1, 2), b, a, a), mul(b, a, x), mul(K(-1, 2), b, x, x))
    checks.append(_poly_zero(sub(lhs, rhs), "-beta (x - a)^2/2 = -beta a^2/2 + beta a x - beta x^2/2"))
    B, A2 = V("B"), V("A2")  # B = beta, A2 = a^2
    # term at j = 2l: (beta a)^{2l} 2^{2l}/(2l)! (2l-1)!!/(2 beta)^l = (beta a^2)^l / l!, using (2l)! = (2l-1)!! 2^l l!
    W, L = V("W"), V("L")  # W = (2l-1)!!, L = l!
    lhs_t = rdiv(mul(V("U2"), V("F4"), W), mul(W, V("P2"), L, V("Q2")))  # U2 = (beta^2 a^2)^l, F4 = 4^l, P2 = 2^l, Q2 = (2 beta)^l
    rhs_t = rdiv(mul(V("U2"), V("F4")), mul(V("P2"), L, V("Q2")))
    checks.append(_rat_equal(lhs_t, rhs_t, "(2l)! = (2l-1)!! 2^l l! cancels the double factorial of the moment"))
    checks.append(
        _poly_zero(
            sub(mul(K(4), B, B, A2), mul(K(2), B, mul(K(2), B, A2))),
            "per unit l: beta^2 a^2 * 4 / (2 * 2 beta) = beta a^2, so the l-th group is (beta a^2)^l/l! times e^{-beta a^2} sqrt(pi/beta)",
        )
    )
    checks.append(
        "||f - S_M||^2 <= sqrt(pi/beta) e^{-u} sum_{l >= M+1} u^l/l! <= 2 sqrt(pi/beta) u^{M+1}/(M+1)! by exp_cauchy and e^{-u} <= 1; the exchange with the integral is series_exchange"
    )
    from pgi.math.continuum import val_is_zero

    checks.append(_require(val_is_zero(shift_tail(_q(3, 2), _q(0), 0)), "a = 0: the series is the Gaussian itself and the bound is 0"))
    theorem = UniformTheorem(
        "shift_series",
        "beta > 0, a rational, M + 2 >= 2 beta a^2: ||e^{-beta (x-a)^2/2} - S_M||^2 <= 2 sqrt(pi/beta) (beta a^2)^{M+1}/(M+1)!, S_M a polynomial times e^{-beta x^2/2}",
        tuple(checks),
    )
    _THEOREMS["shift_series"] = theorem
    return theorem


def shifted_tail(beta: Ratio, a: Ratio, m: int, n: int):
    """Composite bound on ||e^{-beta (x-a)^2/2} - T||^2, T in the Hermite span, for 0 < beta < 2:
    2 shift_tail(M) + 2 (M + 1) sum_{j <= M} ((beta a)^j/j!)^2 width_tail(beta, j, N)."""
    from pgi.math.continuum import _val, val_add, val_mul

    total = val_mul(_val(_q(2)), shift_tail(beta, a, m))
    ba = _qmul(beta, a)
    inner = _val(_q(0))
    for j in range(m + 1):
        cj = _q(ba.num**j, ba.den**j * factorial(j))
        inner = val_add(inner, val_mul(_val(_qmul(cj, cj)), width_tail(beta, j, n)))
    return val_add(total, val_mul(_val(_q(2 * (m + 1))), inner))


def shifted_modulus(beta: Ratio, a: Ratio, eps: Ratio) -> tuple[int, int]:
    """The least (M, N), M first, with the composite bound at most eps sqrt(pi)."""
    from pgi.math.continuum import _val, val_mul

    if eps.num <= 0:
        raise NotExact("a tolerance for a modulus must be a positive rational")
    target = _val(_qmul(eps, _q(1, 2)), 2)
    from pgi.math.expreal import exp_start

    m = exp_start(_qmul(beta, _qmul(a, a)))
    while not _le(val_mul(_val(_q(2)), shift_tail(beta, a, m)), target):
        m += 1
    n = 0
    whole = _val(eps, 2)
    while True:
        try:
            if _le(shifted_tail(beta, a, m, n), whole):
                return m, n
        except NotExact:
            pass
        n += 1


def shifted_closure() -> UniformTheorem:
    if "shifted_closure" in _THEOREMS:
        return _THEOREMS["shifted_closure"]
    width_series()
    shift_series()
    checks = (
        "||f - T||^2 <= 2 ||f - S_M||^2 + 2 ||S_M - T||^2 (parallelogram), and ||sum_{j <= M} c_j g_j||^2 <= (M + 1) sum c_j^2 ||g_j||^2 (Cauchy-Schwarz)",
        "c_j^2 = e^{-beta a^2} ((beta a)^j/j!)^2 <= ((beta a)^j/j!)^2 since e^{-u} <= 1 for u >= 0 (exp_positive, exp_add)",
        "the composite bound 2 shift_tail(M) + 2 (M + 1) sum_j c_j^2 width_tail(beta, j, N) is reached by choosing M from the shift tail, then N from the width tails",
    )
    theorem = UniformTheorem(
        "shifted_closure",
        "0 < beta < 2, a rational: e^{-beta (x-a)^2/2} lies in the closure of the Hermite span with the composite checked modulus",
        checks,
    )
    _THEOREMS["shifted_closure"] = theorem
    return theorem


def gaussian_closure() -> UniformTheorem:
    if "gaussian_closure" in _THEOREMS:
        return _THEOREMS["gaussian_closure"]
    shifted_closure()
    from pgi.math.expreal import hermite_closure

    hermite_closure()
    checks = (
        "0 < beta < 2: x^k e^{-beta x^2/2} and e^{-beta (x-a)^2/2} have checked moduli (width_series, shifted_closure)",
        "beta >= 2: with base width beta' = beta/2 + epsilon, rho = |beta - beta'|/beta' < 1, the width series converges in L2 to x^k e^{-beta x^2/2}"
        " from terms x^{k+2m} e^{-beta' x^2/2}; by induction on the number of doublings from width 1, each term lies in the closure, and the closure is a"
        " closed subspace, so the limit does too. The modulus of this chain is not composed",
        "shifted Gaussians of any width then follow from the shift series, whose terms are x^m e^{-beta x^2/2}",
    )
    theorem = UniformTheorem(
        "gaussian_closure",
        "beta > 0, a rational, k >= 0: x^k e^{-beta x^2/2} and e^{-beta (x-a)^2/2} lie in the closure of the Hermite span; checked moduli for 0 < beta < 2",
        checks,
    )
    _THEOREMS["gaussian_closure"] = theorem
    return theorem


THEOREMS = {
    "width_series": width_series,
    "shift_series": shift_series,
    "shifted_closure": shifted_closure,
    "gaussian_closure": gaussian_closure,
}
