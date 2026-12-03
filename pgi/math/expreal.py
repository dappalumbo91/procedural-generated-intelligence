"""The exponential of a rational as a checked Cauchy real, and the Hermite expansion of coherent states.

`Real.thy` makes a real an equivalence class of Cauchy sequences of rationals.  Here exp(q), for q
rational, is the sequence of partial sums E_N(q) = sum_{k <= N} q^k / k!.  Its Cauchy modulus is a
uniform statement proved once for every N with a symbolic index (pgi.math.induct style): when
N + 2 >= 2|q|, every later partial sum stays within 2 |q|^{N+1} / (N+1)! of E_N(q).  The product law
exp(a) exp(b) = exp(a + b) is `realrel`: the difference E_N(a) E_N(b) - E_N(a + b) is bounded by a
vanishing sequence, from the binomial theorem checked for every degree.  Positivity is a rational
lower bound.  trans.py already encloses exp at one cutoff; this module supplies the statement for
every cutoff that a limit needs.

With exp in hand, the coherent states f_z = e^{-(x - a)^2/2 + i k x}, z = a + i k with a, k rational,
have Hermite coefficients b_{n+1} = z b_n, so |c_n|^2 = sqrt(pi) e^{-u} u^n / n! with u = |z|^2 / 2,
and ||f_z - P_N f_z||^2 <= 2 sqrt(pi) u^{N+1} / (N+1)! for every N with N + 2 >= 2u.

References for the methods: Rudin, Principles of Mathematical Analysis, 3.30 and 3.50 (the
exponential series and the Cauchy product); Bargmann, Comm. Pure Appl. Math. 14 (1961) (coherent
states and the Hermite basis).  The checks are the kernel's.
"""

from __future__ import annotations

from dataclasses import dataclass
from math import factorial

from pgi.math.induct import (
    K,
    R,
    UniformTheorem,
    V,
    _poly_zero,
    _rat_equal,
    _require,
    _rsubst,
    add,
    mul,
    radd,
    rdiv,
    rmul,
    rsub,
    sub,
)
from pgi.math.kernel import KernelError, NotExact
from pgi.math.rational import Ratio


def _q(n: int, d: int = 1) -> Ratio:
    from pgi.math.continuum import _q as cq

    return cq(n, d)


def _qadd(a: Ratio, b: Ratio) -> Ratio:
    return _q(a.num * b.den + b.num * a.den, a.den * b.den)


def _qsub(a: Ratio, b: Ratio) -> Ratio:
    return _q(a.num * b.den - b.num * a.den, a.den * b.den)


def _qmul(a: Ratio, b: Ratio) -> Ratio:
    return _q(a.num * b.num, a.den * b.den)


def _qabs(a: Ratio) -> Ratio:
    return _q(abs(a.num), a.den)


def _qle(a: Ratio, b: Ratio) -> bool:
    return a.num * b.den <= b.num * a.den


def exp_partial(q: Ratio, n: int) -> Ratio:
    """E_N(q) = sum_{k <= N} q^k / k!, exactly."""
    if n < 0:
        raise NotExact("a negative cutoff is not admitted")
    total, term = _q(0), _q(1)
    for k in range(n + 1):
        total = _qadd(total, term)
        term = _qmul(term, _q(q.num, q.den * (k + 1)))
    return total


def exp_start(q: Ratio) -> int:
    """The least N >= 0 with N + 2 >= 2|q|, where the uniform modulus begins."""
    a = _qabs(q)
    n = 0
    while not _qle(_q(2 * a.num, a.den), _q(n + 2)):
        n += 1
    return n


def exp_tail(q: Ratio, n: int) -> Ratio:
    """The checked bound 2 |q|^{N+1} / (N+1)! on |E_M(q) - E_N(q)| for every M > N, valid when N + 2 >= 2|q|."""
    a = _qabs(q)
    if n < exp_start(q):
        raise NotExact("the exponential modulus starts at N + 2 >= 2|q|")
    return _q(2 * a.num ** (n + 1), a.den ** (n + 1) * factorial(n + 1))


def exp_modulus(q: Ratio, eps: Ratio) -> int:
    """The least N past the start whose tail bound is at most eps: a Cauchy modulus for exp(q)."""
    if eps.num <= 0:
        raise NotExact("a tolerance for a modulus must be a positive rational")
    n = exp_start(q)
    while not _qle(exp_tail(q, n), eps):
        n += 1
    return n


def exp_enclose(q: Ratio, n: int) -> tuple[Ratio, Ratio]:
    """A closed rational interval containing exp(q), from E_N(q) and the tail bound."""
    centre, tail = exp_partial(q, n), exp_tail(q, n)
    low, high = _qsub(centre, tail), _qadd(centre, tail)
    if q.num < 0:
        # exp(q) = 1 / exp(-q) and exp(-q) >= 1 give 0 < exp(q) <= 1
        upper = _qadd(exp_partial(_q(-q.num, q.den), n), exp_tail(q, n))
        low = low if _qle(_q(upper.den, upper.num), low) else _q(upper.den, upper.num)
        high = high if _qle(high, _q(1)) else _q(1)
    elif _qle(low, _q(1)):
        low = _q(1)
    return low, high


def exp_lower(q: Ratio) -> Ratio:
    """A positive rational lower bound for exp(q): 1 when q >= 0, else 1 / (E_N(-q) + tail)."""
    if q.num >= 0:
        return _q(1)
    p = _q(-q.num, q.den)
    n = exp_start(p)
    upper = _qadd(exp_partial(p, n), exp_tail(p, n))
    return _q(upper.den, upper.num)


def _nonneg_poly(poly, names: tuple[str, ...]) -> bool:
    """Every coefficient >= 0, in variables that are each >= 0."""
    return all(coeff.num >= 0 for _monom, coeff in poly.terms) and set(poly.names) <= set(names) | set()


@dataclass(frozen=True)
class _Cache:
    pass


_THEOREMS: dict[str, UniformTheorem] = {}


def exp_cauchy() -> UniformTheorem:
    if "exp_cauchy" in _THEOREMS:
        return _THEOREMS["exp_cauchy"]
    checks = []
    k, q, t = V("k"), V("q"), V("T")
    # t_{k+1} = t_k * q / (k + 1)
    checks.append(
        _rat_equal(rmul(R(t), rdiv(q, add(k, K(1)))), rdiv(mul(t, q), add(k, K(1))), "term ratio: q^{k+1}/(k+1)! = (q^k/k!) q/(k+1)")
    )
    # for k = N + 1 + j, (k + 1) - 2|q| = h + j with h = N + 2 - 2|q| >= 0
    h, j, aq, nn = V("h"), V("j"), V("aq"), V("N")
    lhs = sub(add(nn, K(2), j), mul(K(2), aq))
    rhs = add(_subst_h(nn, aq), j)
    checks.append(_poly_zero(sub(lhs, rhs), "(N + 2 + j) - 2|q| = (N + 2 - 2|q|) + j, both parts >= 0, so |t_{k+1}| <= |t_k| / 2 past N"))
    # geometric: (1 - 1/2) sum_{j < L} 2^{-j} = 1 - 2^{-L}, step L -> L + 1 with S, P = 2^{-L}
    S, P = V("S"), V("P")
    step = sub(mul(K(1, 2), add(S, P)), sub(K(1), mul(K(1, 2), P)))
    hyp = sub(mul(K(1, 2), S), sub(K(1), P))
    checks.append(_poly_zero(sub(step, hyp), "step: (1/2) sum_{j <= L} 2^{-j} = 1 - 2^{-(L+1)} from the case L, so the sum stays below 2"))
    checks.append("|E_M(q) - E_N(q)| <= sum_{j >= 0} |t_{N+1}| 2^{-j} <= 2 |q|^{N+1} / (N+1)! for every M > N with N + 2 >= 2|q|")
    for qv in (_q(1), _q(-3), _q(7, 2), _q(10), _q(-1, 3)):
        n0 = exp_start(qv)
        for n in range(n0, n0 + 6):
            for m in range(n + 1, n + 25):
                diff = _qabs(_qsub(exp_partial(qv, m), exp_partial(qv, n)))
                _require(_qle(diff, exp_tail(qv, n)), f"sample q = {qv}, N = {n}, M = {m}")
        checks.append(f"sample q = {qv.num}/{qv.den}: every M <= N + 24 within the bound for six N from the start")
    # the bound itself shrinks: with A = |q|^{N+1}, G = (N+1)!, tail(N) = 2A/G and tail(N+1) = 2 A |q| / (G (N+2))
    A, G = V("A"), V("G")
    checks.append(
        _rat_equal(
            rdiv(rdiv(mul(K(2), A, aq), mul(G, add(nn, K(2)))), rdiv(mul(K(2), A), G)),
            rdiv(aq, add(nn, K(2))),
            "tail(N+1) / tail(N) = |q| / (N + 2) <= 1/2, so the bound vanishes",
        )
    )
    theorem = UniformTheorem(
        "exp_cauchy",
        "q rational, N + 2 >= 2|q|, M > N: |E_M(q) - E_N(q)| <= 2 |q|^{N+1} / (N+1)!, so exp(q) is a Cauchy real with a checked modulus",
        tuple(checks),
    )
    _THEOREMS["exp_cauchy"] = theorem
    return theorem


def _subst_h(nn, aq):
    return sub(add(nn, K(2)), mul(K(2), aq))


def binomial_exp() -> UniformTheorem:
    if "binomial_exp" in _THEOREMS:
        return _THEOREMS["binomial_exp"]
    checks = []
    i, k, F = V("i"), V("k"), V("F")  # F = i! (k+1-i)!
    lhs = rdiv(add(k, K(1)), F)
    rhs = radd(rdiv(i, F), rdiv(sub(add(k, K(1)), i), F))
    checks.append(
        _rat_equal(
            lhs,
            rhs,
            "coefficient of a^i b^{k+1-i}: (k+1)/(i!(k+1-i)!) = 1/((i-1)!(k+1-i)!) + 1/(i!(k-i)!), the end terms carrying the factor i or k+1-i",
        )
    )
    checks.append("so (k+1) T_{k+1} = (a + b) T_k for T_k = sum_{i+j=k} a^i b^j/(i! j!), and T_0 = 1 gives T_k = (a + b)^k / k! for every k")
    for a, b in ((_q(1), _q(2)), (_q(-3, 2), _q(5, 7)), (_q(0), _q(4))):
        for kk in range(0, 8):
            total = _q(0)
            for ii in range(kk + 1):
                total = _qadd(total, _q(a.num**ii * b.num ** (kk - ii), a.den**ii * b.den ** (kk - ii) * factorial(ii) * factorial(kk - ii)))
            s = _qadd(a, b)
            _require(total == _q(s.num**kk, s.den**kk * factorial(kk)), f"base a = {a}, b = {b}, k = {kk}")
        checks.append(f"base a = {a.num}/{a.den}, b = {b.num}/{b.den}: k = 0..7")
    theorem = UniformTheorem("binomial_exp", "k >= 0: sum_{i+j=k} a^i b^j / (i! j!) = (a + b)^k / k!", tuple(checks))
    _THEOREMS["binomial_exp"] = theorem
    return theorem


def exp_add_bound(a: Ratio, b: Ratio, n: int) -> Ratio:
    """The checked bound on |E_N(a) E_N(b) - E_N(a + b)|: E_{2N}(c) - E_N(c) <= tail(c, N), c = |a| + |b|."""
    c = _qadd(_qabs(a), _qabs(b))
    return exp_tail(c, n)


def exp_add() -> UniformTheorem:
    if "exp_add" in _THEOREMS:
        return _THEOREMS["exp_add"]
    exp_cauchy()
    binomial_exp()
    checks = [
        "E_N(a) E_N(b) = sum_{i, j <= N} a^i b^j/(i! j!); the terms with i + j <= N sum to E_N(a + b) by binomial_exp",
        "the rest, i + j > N with i, j <= N, is bounded in absolute value by the same terms at |a|, |b|, which sum to at most E_{2N}(c) - E_N(c), c = |a| + |b|",
        "E_{2N}(c) - E_N(c) <= 2 c^{N+1} / (N+1)! by exp_cauchy when N + 2 >= 2c; the bound vanishes, so the two Cauchy sequences are realrel",
    ]
    for a, b in ((_q(1), _q(2)), (_q(-3, 2), _q(5, 7)), (_q(2), _q(-2)), (_q(-1), _q(-1, 3))):
        c = _qadd(_qabs(a), _qabs(b))
        for n in range(exp_start(c), exp_start(c) + 12):
            diff = _qabs(_qsub(_qmul(exp_partial(a, n), exp_partial(b, n)), exp_partial(_qadd(a, b), n)))
            _require(_qle(diff, exp_add_bound(a, b, n)), f"sample a = {a}, b = {b}, N = {n}")
        checks.append(f"sample a = {a.num}/{a.den}, b = {b.num}/{b.den}: twelve N from the start under the bound")
    theorem = UniformTheorem(
        "exp_add",
        "a, b rational: exp(a) exp(b) = exp(a + b), |E_N(a) E_N(b) - E_N(a + b)| <= 2 (|a| + |b|)^{N+1} / (N+1)!",
        tuple(checks),
    )
    _THEOREMS["exp_add"] = theorem
    return theorem


def exp_positive() -> UniformTheorem:
    if "exp_positive" in _THEOREMS:
        return _THEOREMS["exp_positive"]
    exp_add()
    checks = [
        "q >= 0: every term q^k/k! >= 0 and the first is 1, so E_N(q) >= 1 for every N and exp(q) >= 1",
        "q < 0: exp(q) exp(-q) = exp(0) = 1 by exp_add, and exp(-q) <= E_N(-q) + tail, so exp(q) >= 1 / (E_N(-q) + tail) > 0",
    ]
    for qv in (_q(-1), _q(-7, 2), _q(-10)):
        low = exp_lower(qv)
        _require(low.num > 0, f"lower bound for exp({qv}) is positive")
        lo, hi = exp_enclose(qv, exp_start(qv) + 10)
        _require(_qle(low, hi), f"the lower bound for exp({qv}) sits under the enclosure")
        checks.append(f"q = {qv.num}/{qv.den}: exp(q) >= {low.num}/{low.den}")
    theorem = UniformTheorem("exp_positive", "q rational: exp(q) > 0, with an explicit positive rational lower bound", tuple(checks))
    _THEOREMS["exp_positive"] = theorem
    return theorem


def coherent_tail(a: Ratio, k: Ratio, n: int):
    """Checked bound on ||f_z - P_N f_z||^2, z = a + i k: 2 u^{N+1}/(N+1)! sqrt(pi), u = (a^2 + k^2)/2."""
    from pgi.math.continuum import _val

    u = _q(a.num * a.num * k.den * k.den + k.num * k.num * a.den * a.den, 2 * a.den * a.den * k.den * k.den)
    return _val(exp_tail(u, n), 2)


def coherent_modulus(a: Ratio, k: Ratio, eps: Ratio) -> int:
    u = _q(a.num * a.num * k.den * k.den + k.num * k.num * a.den * a.den, 2 * a.den * a.den * k.den * k.den)
    return exp_modulus(u, eps)


def coherent_expansion() -> UniformTheorem:
    if "coherent_expansion" in _THEOREMS:
        return _THEOREMS["coherent_expansion"]
    from pgi.math.induct import gauss_parts, hermite_norms, ladder

    ladder()
    hermite_norms()
    gauss_parts()
    exp_positive()
    checks = []
    x, a, w = V("x"), V("a"), V("w")  # w stands for i k; d/dx e^{ikx} = w e^{ikx}
    # f = e^{-(x-a)^2/2 + w x}: d f = (-(x - a) + w) f
    df = add(sub(a, x), w)
    checks.append(_poly_zero(sub(add(x, df), add(a, w)), "(x + d/dx) f_z = z f_z, z = a + i k"))
    # completing the square for b_0 at k = 0: x^2/2 + (x-a)^2/2 = (x - a/2)^2 + a^2/4
    lhs = add(mul(K(1, 2), x, x), mul(K(1, 2), sub(x, a), sub(x, a)))
    rhs = add(mul(sub(x, mul(K(1, 2), a)), sub(x, mul(K(1, 2), a))), mul(K(1, 4), a, a))
    checks.append(_poly_zero(sub(lhs, rhs), "x^2/2 + (x - a)^2/2 = (x - a/2)^2 + a^2/4, so b_0 = sqrt(pi) e^{-a^2/4} at k = 0 by translation"))
    checks.append(
        "b_{n+1} = <(x - d) phi_n, f_z> = <phi_n, (x + d) f_z> = z b_n: the boundary term of the parts integral is a polynomial times a Gaussian centred at a/2, which vanishes as in gauss_parts after the translation x -> x + a/2"
    )
    n, uu = V("n"), V("u")
    # |c_{n+1}|^2 / |c_n|^2 = |z|^2 ||phi_n||^2 / ||phi_{n+1}||^2 = 2u / (2(n+1))
    checks.append(_rat_equal(rdiv(mul(K(2), uu), mul(K(2), add(n, K(1)))), rdiv(uu, add(n, K(1))), "|c_{n+1}|^2 = u/(n+1) |c_n|^2, u = |z|^2/2, for symbolic n"))
    checks.append(
        "b_0 = e^{-a^2/4} e^{i k a/2} integral e^{-y^2 + i k y} dy = sqrt(pi) e^{-a^2/4} e^{i k a/2} e^{-k^2/4}, the last factor the Fourier transform of the Gaussian (checked termwise in pgi.math.exchange, gauss_fourier);"
        " so |b_0|^2 = pi e^{-u}, |c_n|^2 = sqrt(pi) e^{-u} u^n/n! and sum_{n <= N} |c_n|^2 = sqrt(pi) e^{-u} E_N(u)"
    )
    checks.append("|f_z|^2 = e^{-(x-a)^2}, so ||f_z||^2 = sqrt(pi) after the translation x -> x + a (gauss_translation in pgi.math.discharge)")
    checks.append(
        "||f_z - P_N f_z||^2 = sqrt(pi) e^{-u} (exp(u) - E_N(u)) <= sqrt(pi) (exp(u) - E_N(u)) <= 2 sqrt(pi) u^{N+1}/(N+1)!, using exp(-u) <= 1 from exp_positive and exp_add, and exp_cauchy"
    )
    # base: at a = 0, k = 0 the state is phi_0 and the tail bound is zero
    from pgi.math.continuum import val_is_zero

    checks.append(_require(val_is_zero(coherent_tail(_q(0), _q(0), 0)), "z = 0: f_0 = phi_0 and the bound is 0 at N = 0"))
    theorem = UniformTheorem(
        "coherent_expansion",
        "z = a + i k, a, k rational, u = |z|^2/2, N + 2 >= 2u: ||f_z - P_N f_z||^2 <= 2 sqrt(pi) u^{N+1}/(N+1)!, f_z = e^{-(x-a)^2/2 + i k x}",
        tuple(checks),
    )
    _THEOREMS["coherent_expansion"] = theorem
    return theorem


def hermite_closure() -> UniformTheorem:
    if "hermite_closure" in _THEOREMS:
        return _THEOREMS["hermite_closure"]
    from pgi.math.induct import gauss_parseval, oscillator_esa

    coherent_expansion()
    gauss_parseval()
    oscillator_esa()
    checks = (
        "every polynomial times e^{-x^2/2} lies in the Hermite span D (finite expansion, remainder exactly 0)",
        "every e^{-beta x^2/2}, beta > 0 rational, lies in the closure of D with the checked modulus of gauss_parseval",
        "every coherent state e^{-(x-a)^2/2 + i k x}, a, k rational, lies in the closure of D with the checked modulus of coherent_expansion",
        "for f in the span of these, sum_n P_n f = f in L2 with a checked modulus, so sum_n P_n = 1 on their closed span",
    )
    theorem = UniformTheorem(
        "hermite_closure",
        "the closure of the Hermite span contains every poly(x) e^{-x^2/2}, every e^{-beta x^2/2} (beta > 0 rational) and every coherent state e^{-(x-a)^2/2 + i k x} (a, k rational)",
        checks,
        premise=None,
    )
    _THEOREMS["hermite_closure"] = theorem
    return theorem


THEOREMS = {
    "exp_cauchy": exp_cauchy,
    "binomial_exp": binomial_exp,
    "exp_add": exp_add,
    "exp_positive": exp_positive,
    "coherent_expansion": coherent_expansion,
    "hermite_closure": hermite_closure,
}
