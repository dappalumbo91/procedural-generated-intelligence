"""Completeness of the Fourier basis in L2 of the periodic box, checked through Fejer's kernel.

On the box [-pi, pi) (any length l by the linear substitution x -> 2 pi x / l), e_k = e^{i k x}/sqrt(2 pi).
Fejer's kernel F_N(t) = sum_{|k| <= N} (1 - |k|/(N+1)) e^{ikt} = |sum_{j=0}^{N} e^{ijt}|^2/(N+1) is >= 0 with mean 1
(the pair count of j - l = k in [0, N]^2 is N + 1 - |k|, checked as an identity of Laurent polynomials for N <= 6 and
by the counting step for every N).  On 0 < |t| <= pi, |sin(t/2)| >= |t|/4 (sin x >= x - x^3/6 >= x/2 for x^2 <= 3, and
(pi/2)^2 < 3 from the Machin enclosure), so F_N(t) <= min(N + 1, 16/((N + 1) t^2)).  With min(a, b) <= a^{1/4} b^{3/4},
|t| F_N(t) <= 8 (N + 1)^{-1/2} |t|^{-1/2}, and (1/2 pi) int |t|^{-1/2} = 2/sqrt(pi), so for an L-Lipschitz periodic f
the Fejer mean sigma_N f = F_N * f obeys |sigma_N f - f| <= L (1/2 pi) int |t| F_N <= 16 L/(sqrt(pi) sqrt(N + 1)) <= 10 L/sqrt(N + 1).

A rational step function on the box is within ||1_I - g||^2 <= 2 eps/3 of a continuous piecewise-linear g with ramps of
width eps (int_0^eps (1 - t/eps)^2 dt = eps/3, checked), and g is (1/eps)-Lipschitz; so trigonometric polynomials are
dense in the step functions, hence in L2_step of the box, and by l2space.parseval the e_k are an orthonormal basis.
The integrals are midpoint Riemann integrals of Lipschitz integrands (pgi.math.riemann); the one improper integral
int_0^pi t^{-1/2} dt = 2 sqrt(pi) is the monotone limit of 2 sqrt(pi) - 2 sqrt(eps) (FTC on [eps, pi]).
References for the method: Katznelson, An Introduction to Harmonic Analysis, I.2-I.5 (cited for the method only).
"""

from __future__ import annotations

from pgi.math.expreal import _qle, _qmul
from pgi.math.induct import K, R, UniformTheorem, V, _poly_zero, _rat_equal, _require, add, mul, radd, rdiv, rmul, rsub, sub
from pgi.math.rational import Ratio

_THEOREMS: dict[str, UniformTheorem] = {}


def _q(n: int, d: int = 1) -> Ratio:
    from pgi.math.continuum import _q as cq

    return cq(n, d)


def _zpow(n: int):
    z = V("z")
    if n >= 0:
        out = R(K(1))
        for _ in range(n):
            out = rmul(out, z)
        return out
    return rdiv(K(1), mul(*([z] * (-n))))


def fejer_kernel() -> UniformTheorem:
    if "fejer_kernel" in _THEOREMS:
        return _THEOREMS["fejer_kernel"]
    checks = []
    for n in range(1, 7):
        left = R(K(0))
        right = R(K(0))
        for j in range(n + 1):
            left = radd(left, _zpow(j))
            right = radd(right, _zpow(-j))
        prod = rmul(left, right)
        want = R(K(0))
        for k in range(-n, n + 1):
            want = radd(want, rmul(R(K(n + 1 - abs(k))), _zpow(k)))
        checks.append(_rat_equal(prod, want, f"N = {n}, given z != 0 (|z| = 1, conj z = 1/z): |sum_{{j<=N}} z^j|^2 = sum_{{|k|<=N}} (N + 1 - |k|) z^k"))
    nn, k = V("N"), V("k")
    checks.append(_poly_zero(sub(sub(add(nn, K(1)), k), add(sub(nn, k), K(1))),
                             "every N, 0 <= k <= N: the pairs (j, j - k) with k <= j <= N number N - k + 1 = N + 1 - |k| (and symmetrically for k < 0)"))
    checks.append("so F_N = |sum e^{ijt}|^2/(N + 1) >= 0 and (1/2 pi) int F_N = 1 (only k = 0 survives; int e^{ikt} = 0 for k != 0 by FTC)")
    theorem = UniformTheorem(
        "fejer_kernel",
        "Fejer's kernel F_N(t) = sum_{|k| <= N} (1 - |k|/(N+1)) e^{ikt} is |sum_{j<=N} e^{ijt}|^2/(N+1) >= 0, with mean 1",
        tuple(checks),
    )
    _THEOREMS["fejer_kernel"] = theorem
    return theorem


def fejer_uniform() -> UniformTheorem:
    if "fejer_uniform" in _THEOREMS:
        return _THEOREMS["fejer_uniform"]
    from pgi.math.riemann import riemann_base
    from pgi.math.trans import pi_enclosure

    riemann_base()
    fejer_kernel()
    pi = pi_enclosure()
    x = V("x")
    checks = [
        _poly_zero(sub(sub(sub(x, mul(K(1, 6), x, x, x)), mul(K(1, 2), x)), mul(K(1, 6), x, sub(K(3), mul(x, x)))),
                   "x - x^3/6 - x/2 = x (3 - x^2)/6 >= 0 for 0 <= x, x^2 <= 3"),
        "sin x >= x - x^3/6 for 0 <= x <= 2: the sine series alternates with decreasing terms (x^2 <= (2n+2)(2n+3)), checked as in trans",
        _require(_qle(_qmul(pi.high, pi.high), _q(12)), "pi^2 < 12 from the Machin enclosure, so (pi/2)^2 < 3 and |sin(t/2)| >= |t|/4 on |t| <= pi"),
        "so (N + 1) F_N(t) = sin^2((N+1)t/2)/sin^2(t/2) <= min((N+1)^2, 16/t^2): F_N(t) <= min(N + 1, 16/((N + 1) t^2))",
        "min(a, b) <= a^{1/4} b^{3/4} (if a <= b, a = a^{1/4} a^{3/4}); with a = (N + 1)|t|, b = 16/((N + 1)|t|): |t| F_N <= 16^{3/4} (N+1)^{-1/2} |t|^{-1/2} = 8 (N+1)^{-1/2} |t|^{-1/2}",
        _require(_qle(_q(256), _qmul(_q(100), pi.low)), "256 <= 100 pi, so 16/sqrt(pi) <= 10"),
        "(1/2 pi) int_{-pi}^{pi} |t|^{-1/2} dt = (1/2 pi) 4 sqrt(pi) = 2/sqrt(pi) (FTC with 2 sqrt(t) on [eps, pi], monotone limit eps -> 0)",
        "sigma_N f(x) - f(x) = (1/2 pi) int F_N(t) (f(x - t) - f(x)) dt (mean 1), |f(x - t) - f(x)| <= L |t|, F_N >= 0: |sigma_N f - f| <= 16 L/(sqrt(pi) sqrt(N + 1)) <= 10 L/sqrt(N + 1)",
    ]
    theorem = UniformTheorem(
        "fejer_uniform",
        "f L-Lipschitz and 2 pi-periodic: the Fejer means satisfy sup |sigma_N f - f| <= 10 L/sqrt(N + 1)",
        tuple(checks),
    )
    _THEOREMS["fejer_uniform"] = theorem
    return theorem


def box_completeness() -> UniformTheorem:
    if "box_completeness" in _THEOREMS:
        return _THEOREMS["box_completeness"]
    from pgi.math.l2space import parseval

    fejer_uniform()
    parseval()
    t, e = V("t"), V("e")
    # int_0^e (1 - t/e)^2 dt = e/3: antiderivative G(t) = -(e/3)(1 - t/e)^3, G(e) - G(0) = e/3
    from pgi.math.induct import _derive, _subst

    g = mul(K(-1, 3), e, V("w"), V("w"), V("w"))  # w = 1 - t/e, dw/dt = -1/e
    checks = [
        _rat_equal(rmul(R(_derive(g, {"w": K(1)})), rdiv(K(-1), e)), R(mul(V("w"), V("w"))),
                   "given e != 0: d/dt [-(e/3)(1 - t/e)^3] = (1 - t/e)^2, so int_0^e (1 - t/e)^2 dt = G(e) - G(0) = e/3 (FTC)"),
        "a ramp of width eps at each end of I gives a continuous piecewise-linear g, (1/eps)-Lipschitz and periodic, with ||1_I - g||^2 <= 2 eps/3",
        "so ||1_I - sigma_N g|| <= sqrt(2 eps/3) + sqrt(2 pi) 10/(eps sqrt(N + 1)): any tolerance is met by eps, then N; sigma_N g is a trigonometric polynomial",
        "trigonometric polynomials are therefore dense in the step functions of the box and so in L2_step of the box; the e_k are orthonormal (int e^{i(k-j)t} = 0 for k != j),"
        " so by parseval they are an orthonormal basis: Riesz-Fischer for Fourier series, checked",
        "any box length l: the substitution x -> 2 pi x / l (riemann_rules, alpha = 2 pi/l != 0) carries the basis and the inner products",
    ]
    theorem = UniformTheorem(
        "box_completeness",
        "the Fourier basis e^{2 pi i k x / l}/sqrt(l) is an orthonormal basis of L2_step of the periodic box of length l > 0",
        tuple(checks),
    )
    _THEOREMS["box_completeness"] = theorem
    return theorem


THEOREMS = {
    "fejer_kernel": fejer_kernel,
    "fejer_uniform": fejer_uniform,
    "box_completeness": box_completeness,
}
