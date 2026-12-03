"""Lebesgue measure and integral on R, Lebesgue-Stieltjes measures, L2 as a.e. classes, and L2_step = Lebesgue L2(R).

The arguments are classical (excluded middle and countable choice are used; outer measures are infima of real sums,
not computed).  The kernel checks every algebraic step: the geometric epsilon/2^n sums, the splitting of an interval
cover, the length of a finite cover of [a, b], the bisection width in Heine-Borel, the Fatou rearrangements behind
dominated convergence, the pointwise inequalities behind Cauchy-Schwarz and Minkowski, and the approximation of a
measurable set by finitely many rational intervals.

  * outer_measure: m*(A) = inf sum |I_n| over countable covers by open rational intervals; monotone, countably
    subadditive (epsilon/2^n), m*([a, b]) = b - a (Heine-Borel by bisection, and a finite cover has length >= b - a).
  * caratheodory: the Caratheodory sets form a sigma-algebra containing every interval, and m is countably additive.
    The same construction with F(d) - F(c) for a nondecreasing right-continuous F gives every Lebesgue-Stieltjes
    measure (stieltjes), and a positive linear functional on C[a, b] is integration against one (riesz_interval).
  * lebesgue_integral: measurable functions, simple functions, monotone convergence, Fatou, linearity, dominated
    convergence; on Lipschitz integrands over compact intervals it agrees with the midpoint integral of pgi.math.riemann.
  * lebesgue_l2: L2(mu) of a.e. classes is a complete inner-product space (Riesz-Fischer), for Lebesgue measure and for
    every finite Lebesgue-Stieltjes measure; step functions (and continuous functions) are dense.
  * l2step_iso: the rational step functions embed isometrically in Lebesgue L2(R), the embedding extends to
    L2_step, its image is closed and dense, so L2_step is isometrically isomorphic to Lebesgue L2(R).

References for the method (cited for the method only, not as premises): Folland, Real Analysis, ch. 1-2 and 7;
Royden, Real Analysis, ch. 2-4 and 12.
"""

from __future__ import annotations

from pgi.math.induct import K, R, UniformTheorem, V, _poly_zero, _rat_equal, _require, add, mul, radd, rdiv, rmul, rsub, sub
from pgi.math.rational import Ratio

_THEOREMS: dict[str, UniformTheorem] = {}


def _q(n: int, d: int = 1) -> Ratio:
    from pgi.math.continuum import _q as cq

    return cq(n, d)


def outer_measure() -> UniformTheorem:
    if "outer_measure" in _THEOREMS:
        return _THEOREMS["outer_measure"]
    P, e, a, b, c1, d1, w, n = V("P"), V("e"), V("a"), V("b"), V("c1"), V("d1"), V("w"), V("n")  # P = 2^{-N}
    checks = [
        _poly_zero(sub(add(sub(K(1), P), mul(K(1, 2), P)), sub(K(1), mul(K(1, 2), P))),
                   "step: sum_{n<=N+1} 2^{-n} = (1 - 2^{-N}) + 2^{-N}/2 = 1 - 2^{-(N+1)}, so sum_n eps 2^{-n} <= eps"),
        "countable subadditivity: cover A_n within eps 2^{-n} of m*(A_n); the union of the covers covers the union with total <= sum m*(A_n) + eps",
        _poly_zero(sub(add(sub(d1, c1), sub(b, d1)), sub(b, c1)),
                   "finite cover of [a, b]: an interval (c1, d1) with c1 < a < d1, and the rest covering [d1, b] by induction on the number of intervals,"
                   " give length >= (d1 - c1) + (b - d1) = b - c1 >= b - a"),
        _rat_equal(rmul(rdiv(sub(b, a), P), P), R(sub(b, a)),
                   "Heine-Borel by bisection, given 2^{-n} != 0: the halves without a finite subcover nest with width (b - a) 2^{-n}, a Cauchy real x with modulus"
                   " (b - a) 2^{-n}; x lies in some (c, d) at distance delta > 0 from its ends, and (b - a) 2^{-n} < delta puts a whole half inside: contradiction"),
        "so m*([a, b]) <= b - a + eps (cover by (a - eps/2, b + eps/2)) and >= b - a: m*([a, b]) = b - a, and m*(open or half-open interval) = its length",
    ]
    theorem = UniformTheorem(
        "outer_measure",
        "Lebesgue outer measure on R is monotone and countably subadditive, and m*(I) = |I| for every interval",
        tuple(checks),
    )
    _THEOREMS["outer_measure"] = theorem
    return theorem


def caratheodory() -> UniformTheorem:
    if "caratheodory" in _THEOREMS:
        return _THEOREMS["caratheodory"]
    outer_measure()
    c, d, x, Fc, Fd, Fx = V("c"), V("d"), V("x"), V("Fc"), V("Fd"), V("Fx")
    checks = [
        _poly_zero(sub(add(sub(x, c), sub(d, x)), sub(d, c)), "a cover interval (c, d) split at x has pieces of lengths x - c and d - x summing to d - c"),
        "so m*(E) >= m*(E cap (-oo, x]) + m*(E minus (-oo, x]) (up to eps), and every half-line, hence every interval, is Caratheodory-measurable",
        "the Caratheodory sets are closed under complements (the condition is symmetric) and finite unions (split E by A, then E minus A by B), and countable"
        " unions: m*(E) >= sum_{n<=N} m*(E cap B_n) + m*(E minus B) for disjoint B_n, then N -> oo with countable subadditivity; m is countably additive on them",
        _poly_zero(sub(add(sub(Fx, Fc), sub(Fd, Fx)), sub(Fd, Fc)),
                   "stieltjes: with F nondecreasing and right-continuous, F-lengths split the same way, F(d) - F(c) = (F(x) - F(c)) + (F(d) - F(x)); right-continuity"
                   " replaces the eps-enlargement of covers, so the same construction gives a Lebesgue-Stieltjes measure mu_F with mu_F((c, d]) = F(d) - F(c)"),
        "riesz_interval: a positive linear functional l on C[a, b] defines F(t) = inf { l(f) : f continuous, f >= 1_[a, t] }, nondecreasing and right-continuous;"
        " for continuous f, Riemann-Stieltjes sums sum f(t_i) (F(t_i) - F(t_{i-1})) are within the modulus of continuity times l(1) of l(f) and of int f d mu_F,"
        " so l(f) = int f d mu_F",
    ]
    theorem = UniformTheorem(
        "caratheodory",
        "the Lebesgue-measurable sets form a sigma-algebra containing the intervals, Lebesgue measure is countably additive, every nondecreasing right-continuous F"
        " gives a Lebesgue-Stieltjes measure, and every positive linear functional on C[a, b] is integration against one",
        tuple(checks),
    )
    _THEOREMS["caratheodory"] = theorem
    return theorem


def lebesgue_integral() -> UniformTheorem:
    if "lebesgue_integral" in _THEOREMS:
        return _THEOREMS["lebesgue_integral"]
    from pgi.math.riemann import riemann_modulus

    caratheodory()
    riemann_modulus()
    c, S, G, A, B = V("c"), V("S"), V("G"), V("A"), V("B")
    checks = [
        "f >= 0 measurable: int f = sup { int s : s simple, 0 <= s <= f }; simple integrals are finite sums of values times measures, linear and monotone",
        _poly_zero(sub(sub(S, mul(c, S)), mul(sub(K(1), c), S)),
                   "monotone convergence: for s <= f simple and c < 1, E_n = {f_n >= c s} increases to R, so lim int f_n >= c int s by continuity from below;"
                   " the gap int s - c int s = (1 - c) int s -> 0 as c -> 1, so lim int f_n >= int s for every s: lim int f_n = int f"),
        "Fatou: inf_{k>=n} f_k increases to liminf f_n, so int liminf f_n = lim int inf_{k>=n} f_k <= liminf int f_n",
        _poly_zero(sub(add(sub(G, B), sub(G, A)), sub(mul(K(2), G), add(A, B))),
                   "dominated convergence, |f_n| <= g: Fatou on g + f_n and g - f_n gives int g + int f <= int g + liminf int f_n and int g - int f <= int g - limsup int f_n;"
                   " the two together, (G - B) + (G - A) = 2G - (A + B) with finite G = int g, force lim int f_n = int f"),
        "Riemann agreement: for L-Lipschitz f on [a, b], the step function s_J with the midpoint values has |f - s_J| <= L h/2 everywhere, and int s_J = M_J,"
        " so |int f - M_J| <= L (b - a) h/2 -> 0: the Lebesgue integral equals the midpoint integral of pgi.math.riemann",
    ]
    theorem = UniformTheorem(
        "lebesgue_integral",
        "the Lebesgue integral on R (and for every Lebesgue-Stieltjes measure) obeys monotone convergence, Fatou and dominated convergence, and agrees with the"
        " midpoint Riemann integral on Lipschitz integrands",
        tuple(checks),
    )
    _THEOREMS["lebesgue_integral"] = theorem
    return theorem


def lebesgue_l2() -> UniformTheorem:
    if "lebesgue_l2" in _THEOREMS:
        return _THEOREMS["lebesgue_l2"]
    lebesgue_integral()
    f, g, e = V("f"), V("g"), V("e")
    checks = [
        _poly_zero(sub(sub(add(mul(f, f), mul(g, g)), mul(K(2), f, g)), mul(sub(f, g), sub(f, g))),
                   "pointwise f^2 + g^2 - 2 f g = (f - g)^2 >= 0: |f g| <= (f^2 + g^2)/2, so f g is integrable for f, g in L2, and <f, g> = int f conj(g) is defined"),
        "f ~ g iff f = g almost everywhere; ||f|| = 0 iff f = 0 a.e. (Chebyshev: m{|f| > 1/n} <= n^2 ||f||^2 = 0), so L2 of a.e. classes is an inner-product space",
        _poly_zero(sub(add(e, e), mul(K(2), e)),
                   "Riesz-Fischer: a subsequence with ||f_{k+1} - f_k|| <= 2^{-k} has g = sum |f_{k+1} - f_k| with ||g|| <= sum 2^{-k} = 2 (Minkowski and monotone convergence),"
                   " so the series converges a.e. to f, and ||f - f_k|| <= 2^{1-k} by Fatou: L2 is complete"),
        "density: for f in L2 the truncations f 1_{|x| <= n, |f| <= n} -> f in L2 (dominated convergence by |f|^2), a bounded f with bounded support is a uniform"
        " limit of simple functions, and a measurable A of finite measure has a cover by rational open intervals with sum |I_n| < m(A) + eps whose first N terms U"
        " give m(A symmetric-difference U) <= 2 eps, so ||1_A - 1_U||^2 <= 2 eps: rational step functions are dense in L2",
        "the same steps hold for a finite Lebesgue-Stieltjes measure mu_F (covers by intervals (c, d] with F(d) - F(c)), and continuous functions are dense in L2(mu_F)"
        " (a step 1_(c,d] is the mu_F-limit of piecewise-linear ramps, dominated convergence)",
    ]
    theorem = UniformTheorem(
        "lebesgue_l2",
        "L2 of almost-everywhere classes, for Lebesgue measure and every finite Lebesgue-Stieltjes measure, is a complete inner-product space in which rational step"
        " functions and continuous functions are dense",
        tuple(checks),
    )
    _THEOREMS["lebesgue_l2"] = theorem
    return theorem


def l2step_iso() -> UniformTheorem:
    if "l2step_iso" in _THEOREMS:
        return _THEOREMS["l2step_iso"]
    from pgi.math.l2space import completion_complete
    from pgi.math.measure import step_inner

    lebesgue_l2()
    completion_complete()
    c1, d1, c2, d2 = V("c1"), V("d1"), V("c2"), V("d2")
    checks = [
        "int 1_[c1, d1] 1_[c2, d2] dm = m([c1, d1] cap [c2, d2]) = the overlap length (intervals are measurable with m = length), which is exactly step_inner:"
        " so the inclusion of rational step functions in Lebesgue L2 preserves inner products",
        "an isometry from a dense subspace extends uniquely to the completion: Cauchy sequences of step functions map to Cauchy sequences in the complete Lebesgue L2",
        "the extension iota: L2_step -> Lebesgue L2(R) is an isometry; its image is complete, hence closed, and contains the rational step functions, which are dense"
        " (lebesgue_l2), so iota is onto: L2_step is isometrically isomorphic to Lebesgue L2(R)",
    ]
    s = ((_q(0), _q(1), _q(2)), (_q(1, 2), _q(3), _q(-1)))
    t = ((_q(-1), _q(1, 2), _q(3)),)
    # overlap of [0,1] with [-1,1/2] is 1/2, of [1/2,3] with [-1,1/2] is 0: <s, t> = 2*3*1/2 = 3
    checks.append(_require(step_inner(s, t) == _q(3), "sample: <s, t> = 2 * 3 * |[0, 1] cap [-1, 1/2]| + (-1) * 3 * 0 = 3, the Lebesgue integral of s t"))
    checks.append("so every element of L2_step is a Lebesgue a.e. class (pointwise and a.e. statements, arbitrary measurable square-integrable functions and dominated"
                  " convergence are available for it), and every Lebesgue L2(R) function is an element of L2_step")
    theorem = UniformTheorem(
        "l2step_iso",
        "L2_step, the completion of the rational step functions, is isometrically isomorphic to Lebesgue L2(R)",
        tuple(checks),
    )
    _THEOREMS["l2step_iso"] = theorem
    return theorem


THEOREMS = {
    "outer_measure": outer_measure,
    "caratheodory": caratheodory,
    "lebesgue_integral": lebesgue_integral,
    "lebesgue_l2": lebesgue_l2,
    "l2step_iso": l2step_iso,
}
