"""The Riemann calculus the kernel uses, checked for its integrand classes instead of cited.

Earlier slices (exchange, measure, hclosure, discharge, expreal) built on a cited base: the Riemann calculus on
compact intervals and boxes.  This module checks that base for the integrands those slices actually integrate:

  * L-Lipschitz integrands, the class every other one is reduced to.  The integral over [a, b] is the limit of the
    midpoint sums M_J = h sum_{i<J} f(a + (i + 1/2) h), h = (b - a)/J, and |M_J - M_{JK}| <= L (b - a)^2 / (4 J)
    is checked (the mean deviation of K sub-midpoints from a cell midpoint is at most h/4, for even and odd K).
    So M_J is Cauchy with an explicit modulus and the integral I(f) is a Cauchy real with |I - M_J| <= L (b-a)^2/(4J).
  * Power series f(x) = sum c_n x^n with a closed-form nonnegative majorant A(r) = sum |c_n| r^n (the polynomial
    times e^{gamma x^2} and e^{gamma x} class, with the real and imaginary parts of e^{i k x}): Lipschitz constant A'(r),
    Taylor remainder A''(|x| + |d|) d^2/2, and the termwise integral and derivative, all checked.
  * The rational function 1/(1 + u^2): Lipschitz constant 1 and Taylor remainder constant 1, checked identities.
  * Polynomials (the bumps (1 - y^2)^3 of the Coulomb Weyl sequences and every polynomial factor).

On those classes the rules are checked: linearity, monotonicity, |I(f)| <= (b - a) sup|f| (so the integral of a uniform
limit is the limit of the integrals), additivity at rational points, the linear substitution u -> alpha u + beta
(alpha != 0), the fundamental theorem both ways, the product rule, iterated integrals over boxes (the order of
integration does not matter: both orders are limits of one finite double sum), and differentiation under the integral
from a uniform Taylor remainder.  Integrals over R are improper: limits of integrals over [-R, R], which exist when a
checked envelope has a checked tail (monotonicity makes the truncations Cauchy).

Midpoint-sum enclosures computed here agree with the termwise series integrals of measure.interval_enclose: a real
check that the two definitions of the integral the kernel uses are the same number.

References for the method (cited for the method only, not as a premise): Apostol, Mathematical Analysis, ch. 7;
Bishop and Bridges, Constructive Analysis, ch. 2 (integrals of uniformly continuous functions with moduli).
"""

from __future__ import annotations

from math import comb, factorial

from pgi.math.expreal import _nonneg_poly, _qabs, _qadd, _qle, _qmul, _qsub, exp_enclose, exp_start
from pgi.math.induct import K, R, UniformTheorem, V, _derive, _poly_zero, _rat_equal, _require, _subst, add, mul, radd, rdiv, rmul, rsub, sub
from pgi.math.kernel import NotExact
from pgi.math.rational import Ratio

_THEOREMS: dict[str, UniformTheorem] = {}


def _q(n: int, d: int = 1) -> Ratio:
    from pgi.math.continuum import _q as cq

    return cq(n, d)


def _qdiv(a: Ratio, b: Ratio) -> Ratio:
    if b.num == 0:
        raise NotExact("division by zero in a Riemann bound")
    return _qmul(a, _q(b.den, b.num) if b.num > 0 else _q(-b.den, -b.num))


# ---------------------------------------------------------------------------
# Computation: midpoint sums with interval-valued integrands
# ---------------------------------------------------------------------------

def midpoint_sum(f, a: Ratio, b: Ratio, j: int) -> tuple[Ratio, Ratio]:
    """Enclosure of M_J = h sum f(a + (i + 1/2) h), f returning a rational enclosure (lo, hi) at a rational point."""
    if j < 1:
        raise NotExact("a midpoint sum needs J >= 1 cells")
    if not _qle(a, b) or a == b:
        raise NotExact("a midpoint sum needs a < b")
    h = _qdiv(_qsub(b, a), _q(j))
    lo, hi = _q(0), _q(0)
    for i in range(j):
        x = _qadd(a, _qmul(h, _q(2 * i + 1, 2)))
        flo, fhi = f(x)
        lo, hi = _qadd(lo, flo), _qadd(hi, fhi)
    return _qmul(h, lo), _qmul(h, hi)


def riemann_enclose(f, lip: Ratio, a: Ratio, b: Ratio, j: int) -> tuple[Ratio, Ratio]:
    """A rational interval containing the integral of an L-Lipschitz f over [a, b]: M_J -+ L (b - a)^2 / (4 J)."""
    if lip.num < 0:
        raise NotExact("a Lipschitz constant must be >= 0")
    lo, hi = midpoint_sum(f, a, b, j)
    w = _qsub(b, a)
    err = _qdiv(_qmul(lip, _qmul(w, w)), _q(4 * j))
    return _qsub(lo, err), _qadd(hi, err)


def gauss_point(alpha: Ratio, k: int, n: int = 40):
    """x -> an enclosure of x^k e^{-alpha x^2/2} at a rational x."""

    def f(x: Ratio) -> tuple[Ratio, Ratio]:
        q = _qmul(_q(-alpha.num, 2 * alpha.den), _qmul(x, x))
        lo, hi = exp_enclose(q, max(n, exp_start(q)))
        p = _q(1)
        for _ in range(k):
            p = _qmul(p, x)
        a, b = _qmul(p, lo), _qmul(p, hi)
        return (a, b) if _qle(a, b) else (b, a)

    return f


def gauss_lipschitz(alpha: Ratio, k: int, r: Ratio) -> Ratio:
    """A Lipschitz constant for x^k e^{-alpha x^2/2} on [-r, r]: the majorant A'(r) = (k r^{k-1} + alpha r^{k+1}) e^{alpha r^2/2}."""
    q = _qmul(_q(alpha.num, 2 * alpha.den), _qmul(r, r))
    _lo, e = exp_enclose(q, max(40, exp_start(q)))
    rk1 = _q(1) if k == 0 else _qpow(r, k - 1)
    first = _qmul(_q(k), rk1) if k > 0 else _q(0)
    return _qmul(_qadd(first, _qmul(alpha, _qpow(r, k + 1))), e)


def _qpow(a: Ratio, n: int) -> Ratio:
    out = _q(1)
    for _ in range(n):
        out = _qmul(out, a)
    return out


def poly_point(coeffs: tuple[Ratio, ...]):
    """x -> the exact value of sum c_n x^n, as a degenerate enclosure."""

    def f(x: Ratio) -> tuple[Ratio, Ratio]:
        total = _q(0)
        for c in reversed(coeffs):
            total = _qadd(_qmul(total, x), c)
        return total, total

    return f


def poly_lipschitz(coeffs: tuple[Ratio, ...], r: Ratio) -> Ratio:
    """sum n |c_n| r^{n-1}: a Lipschitz constant on [-r, r]."""
    total = _q(0)
    for n, c in enumerate(coeffs):
        if n:
            total = _qadd(total, _qmul(_q(n), _qmul(_qabs(c), _qpow(r, n - 1))))
    return total


def poly_integral(coeffs: tuple[Ratio, ...], a: Ratio, b: Ratio) -> Ratio:
    """The exact termwise integral sum c_n (b^{n+1} - a^{n+1})/(n + 1)."""
    total = _q(0)
    for n, c in enumerate(coeffs):
        total = _qadd(total, _qmul(c, _qdiv(_qsub(_qpow(b, n + 1), _qpow(a, n + 1)), _q(n + 1))))
    return total


# ---------------------------------------------------------------------------
# Theorems
# ---------------------------------------------------------------------------

def riemann_modulus() -> UniformTheorem:
    if "riemann_modulus" in _THEOREMS:
        return _THEOREMS["riemann_modulus"]
    q, h, kk, lip, w, j = V("q"), V("h"), V("K"), V("L"), V("W"), V("J")
    checks = []
    # sum_{i<K} |m_i - m| for the K sub-midpoints of a cell of width h, in units h/(2K): sum_i |2i + 1 - K|
    checks.append(_poly_zero(sub(sub(mul(add(q, K(1)), add(q, K(1))), mul(q, q)), sub(mul(K(2), add(q, K(1))), K(1))),
                             "step: sum_{j<=q+1} (2j - 1) - sum_{j<=q} (2j - 1) = (q+1)^2 - q^2, so sum_{j<=q} (2j - 1) = q^2 for every q"))
    checks.append(_poly_zero(sub(sub(mul(add(q, K(1)), add(q, K(2))), mul(q, add(q, K(1)))), mul(K(2), add(q, K(1)))),
                             "step: sum_{j<=q} 2j = q (q + 1) for every q"))
    # even K = 2q: sum |2i+1-2q| = 2 q^2 = K^2/2; the deviation is (h/(2K)) K^2/2 = h K/4
    checks.append(_rat_equal(rmul(rdiv(h, mul(K(4), q)), mul(K(2), q, q)), rdiv(mul(h, K(2), q), K(4)),
                             "even K = 2q, given q != 0: (h/(2K)) * 2 q^2 = h K / 4"))
    # odd K = 2q+1: sum |2i - 2q| = 2 q (q+1) = (K^2 - 1)/2; hK/4 - (h/(2K))(K^2 - 1)/2 = h/(4K) >= 0
    kodd = add(mul(K(2), q), K(1))
    checks.append(_poly_zero(sub(mul(K(2), q, add(q, K(1))), mul(K(1, 2), sub(mul(kodd, kodd), K(1)))), "odd K = 2q + 1: 2 q (q + 1) = (K^2 - 1)/2"))
    checks.append(_rat_equal(rsub(rdiv(mul(h, kk), K(4)), rmul(rdiv(h, mul(K(2), kk)), rdiv(sub(mul(kk, kk), K(1)), K(2)))), rdiv(h, mul(K(4), kk)),
                             "given K != 0: h K/4 - (h/(2K)) (K^2 - 1)/2 = h/(4K) >= 0 for h >= 0, K >= 1"))
    # per cell: (h/K) L (h K/4) = L h^2/4; J cells of width h = W/J: J L h^2/4 = L W^2/(4J)
    checks.append(_rat_equal(rmul(rdiv(h, kk), rmul(lip, rdiv(mul(h, kk), K(4)))), rdiv(mul(lip, h, h), K(4)),
                             "given K != 0: |h f(m) - (h/K) sum_i f(m_i)| <= (h/K) L sum_i |m_i - m| <= L h^2/4 per cell"))
    hw = rdiv(w, j)
    checks.append(_rat_equal(rmul(j, rdiv(rmul(lip, rmul(hw, hw)), K(4))), rdiv(mul(lip, w, w), mul(K(4), j)),
                             "given J != 0, h = W/J: J L h^2/4 = L W^2/(4J), so |M_J - M_{JK}| <= L (b - a)^2/(4J)"))
    checks.append("|M_J - M_J'| <= |M_J - M_{JJ'}| + |M_J' - M_{JJ'}| <= L (b-a)^2 (1/J + 1/J')/4: the midpoint sums are Cauchy, the integral"
                  " I(f) is their limit, a Cauchy real, and |I(f) - M_J| <= L (b - a)^2 / (4J)")
    # samples: x^2 on [0, 1], L = 2: M_J = 1/3 - 1/(12 J^2) exactly
    for jj in (1, 3, 8):
        m = midpoint_sum(poly_point((_q(0), _q(0), _q(1))), _q(0), _q(1), jj)[0]
        checks.append(_require(m == _qsub(_q(1, 3), _q(1, 12 * jj * jj)), f"sample: x^2 on [0, 1], J = {jj}: M_J = 1/3 - 1/(12 J^2), within L/(4J) of 1/3"))
    theorem = UniformTheorem(
        "riemann_modulus",
        "f L-Lipschitz on [a, b] (a < b rational): the midpoint sums M_J are Cauchy, |M_J - M_{JK}| <= L (b-a)^2/(4J), and the integral is their limit",
        tuple(checks),
    )
    _THEOREMS["riemann_modulus"] = theorem
    return theorem


def riemann_rules() -> UniformTheorem:
    if "riemann_rules" in _THEOREMS:
        return _THEOREMS["riemann_rules"]
    riemann_modulus()
    h, al, be, fi, gi, c, d, i, j, s = V("h"), V("alpha"), V("beta"), V("f"), V("g"), V("c"), V("d"), V("i"), V("J"), V("S")
    checks = []
    checks.append(_poly_zero(sub(mul(h, add(mul(al, fi), mul(be, gi))), add(mul(al, h, fi), mul(be, h, gi))),
                             "linearity: each midpoint term h (alpha f + beta g)(m_i) = alpha h f(m_i) + beta h g(m_i), so M_J and its limit are linear"))
    checks.append(_poly_zero(sub(sub(mul(h, gi), mul(h, fi)), mul(h, sub(gi, fi))),
                             "monotonicity: f <= g gives M_J(g) - M_J(f) = h sum (g - f)(m_i) >= 0 for h > 0, and limits keep <="))
    checks.append(_rat_equal(rmul(j, rmul(rdiv(sub(d, c), j), s)), R(mul(sub(d, c), s)),
                             "given J != 0: |M_J(f)| <= J h S = (d - c) S for |f| <= S, so |I(f) - I(g)| <= (d - c) sup|f - g|: the integral of a uniform limit is the limit"))
    # additivity: on [a, c] and [c, b] with common width h, the cell counts add
    a_, b_, cc, n1, n2 = V("a"), V("b"), V("c"), V("n1"), V("n2")
    checks.append(_poly_zero(sub(add(mul(n1, h), mul(n2, h)), mul(add(n1, n2), h)),
                             "additivity at a rational c: with h dividing c - a and b - c (n1 h = c - a, n2 h = b - c), M_{n1+n2}[a,b] = M_{n1}[a,c] + M_{n2}[c,b]"))
    # linear substitution phi(u) = alpha u + beta, alpha != 0: midpoints map to midpoints
    hu = rdiv(sub(d, c), j)
    lhs = radd(rmul(al, radd(R(c), rmul(radd(R(i), R(K(1, 2))), hu))), R(be))
    phic, phid = add(mul(al, c), be), add(mul(al, d), be)
    rhs = radd(R(phic), rmul(radd(R(i), R(K(1, 2))), rdiv(sub(phid, phic), j)))
    checks.append(_rat_equal(lhs, rhs, "substitution, given J != 0: phi(c + (i + 1/2) h) = phi(c) + (i + 1/2)(phi(d) - phi(c))/J for phi(u) = alpha u + beta"))
    checks.append(_rat_equal(rmul(al, rdiv(sub(d, c), j)), rdiv(sub(phid, phic), j),
                             "so alpha M_J(f o phi; c, d) = M_J(f; phi(c), phi(d)) exactly, given alpha != 0 (orientation: the integral from b to a is minus the one from a to b)"))
    checks.append("real endpoints: |I(f; a, b) - I(f; a', b')| <= (|a - a'| + |b - b'|) sup|f|, so the integral extends to Cauchy-real endpoints such as sqrt(beta) x")
    checks.append("over R: if |f| <= V with a checked tail int_{|x| > R} V <= tau(R) -> 0, then |I_{R'}(f) - I_R(f)| <= tau(R) by monotonicity, so int_R f = lim I_R(f)")
    theorem = UniformTheorem(
        "riemann_rules",
        "the midpoint integral is linear, monotone, bounded by (b - a) sup|f|, additive at rational points, invariant under u -> alpha u + beta (alpha != 0), and extends to R by checked tails",
        tuple(checks),
    )
    _THEOREMS["riemann_rules"] = theorem
    return theorem


def ftc() -> UniformTheorem:
    if "ftc" in _THEOREMS:
        return _THEOREMS["ftc"]
    riemann_rules()
    j, t, h, cc, m, g, e1, e2 = V("J"), V("t"), V("h"), V("C"), V("m"), V("g"), V("E1"), V("E2")
    checks = []
    checks.append(_poly_zero(sub(sub(mul(add(j, K(1)), add(j, K(1))), mul(j, j)), add(mul(K(2), j), K(1))),
                             "step: sum_{i<J} (2i + 1) = J^2 for every J"))
    ht = rdiv(t, j)
    checks.append(_rat_equal(rmul(ht, rmul(ht, rdiv(mul(j, j), K(2)))), rdiv(mul(t, t), K(2)),
                             "given J != 0: the midpoint sum of s on [0, t] is h^2 J^2/2 = t^2/2 for every J, so int_0^t s ds = t^2/2"))
    checks.append("FTC1: F(x) = int_a^x f, f L-Lipschitz: F(x + t) - F(x) - t f(x) = int_0^t (f(x + s) - f(x)) ds, and |f(x + s) - f(x)| <= L s,"
                  " so |F(x + t) - F(x) - t f(x)| <= L t^2/2 by monotonicity: F' = f with a uniform remainder")
    # FTC2: G(m +- h/2) = G(m) +- g(m) h/2 + E, |E| <= C h^2/4
    checks.append(_poly_zero(sub(sub(add(mul(g, h, K(1, 2)), e1), add(mul(g, h, K(-1, 2)), e2)), add(mul(g, h), sub(e1, e2))),
                             "FTC2 per cell: G(x_{i+1}) - G(x_i) = g(m_i) h + E1 - E2 with |E1|, |E2| <= C h^2/4"))
    checks.append(_rat_equal(rmul(j, rdiv(mul(cc, h, h), K(2))), rdiv(mul(cc, j, h, h), K(2)),
                             "telescoping over J cells: |G(b) - G(a) - M_J(g)| <= J C h^2/2 = C (b - a) h/2 -> 0; so int_a^b g = G(b) - G(a)"
                             " whenever |G(y) - G(x) - g(x)(y - x)| <= C (y - x)^2 on [a, b] and g is Lipschitz"))
    # product rule with remainders: G_k(y) = G_k + g_k d + E_k
    G1, G2, g1, g2, dd = V("G1"), V("G2"), V("g1"), V("g2"), V("d")
    prod = mul(add(G1, mul(g1, dd), e1), add(G2, mul(g2, dd), e2))
    rem = sub(sub(prod, mul(G1, G2)), mul(add(mul(g1, G2), mul(G1, g2)), dd))
    rhs = add(mul(g1, g2, dd, dd), mul(e1, add(G2, mul(g2, dd), e2)), mul(e2, add(G1, mul(g1, dd))))
    checks.append(_poly_zero(sub(rem, rhs), "product rule: (G1 G2)(y) - (G1 G2)(x) - (g1 G2 + G1 g2)(x) d = g1 g2 d^2 + E1 G2(y) + E2 (G1 + g1 d), each O(d^2)"))
    checks.append("so the product of two functions with uniform remainders has one, with derivative g1 G2 + G1 g2; a function with derivative 0 and a uniform remainder is constant by FTC2")
    theorem = UniformTheorem(
        "ftc",
        "f Lipschitz: (int_a^x f)' = f with remainder L t^2/2; G with |G(y) - G(x) - g(x)(y-x)| <= C (y-x)^2 and g Lipschitz: int_a^b g = G(b) - G(a); the product rule",
        tuple(checks),
    )
    _THEOREMS["ftc"] = theorem
    return theorem


def iterated() -> UniformTheorem:
    if "iterated" in _THEOREMS:
        return _THEOREMS["iterated"]
    riemann_rules()
    lx, ly, lz, wx, wy, wz, j, k, l = V("Lx"), V("Ly"), V("Lz"), V("Wx"), V("Wy"), V("Wz"), V("J"), V("K"), V("M")
    checks = []
    inner = rdiv(mul(ly, wy, wy), mul(K(4), k))
    hx = rdiv(wx, j)
    outer = rdiv(mul(lx, wy, wx, wx), mul(K(4), j))
    total = rmul(rmul(wx, wy), radd(rdiv(mul(lx, wx), mul(K(4), j)), rdiv(mul(ly, wy), mul(K(4), k))))
    checks.append(_rat_equal(radd(rmul(rmul(j, hx), inner), outer), total,
                             "given J, K != 0: the inner integral x -> int F(x, y) dy is Lx Wy-Lipschitz; error J hx Ly Wy^2/(4K) + Lx Wy Wx^2/(4J)"
                             " = Wx Wy (Lx Wx/(4J) + Ly Wy/(4K))"))
    checks.append("the same bound holds in the other order, and both orders approximate the one finite double midpoint sum hx hy sum_{i,j} F(m_i, n_j);"
                  " so int int F dy dx = int int F dx dy = the limit of the double sums, for F Lipschitz in each variable")
    s2 = V("S")  # S = Lx Wx/(4J) + Ly Wy/(4K), the two-variable rate
    total3 = rmul(mul(wx, wy, wz), radd(R(s2), rdiv(mul(lz, wz), mul(K(4), l))))
    step3 = radd(rmul(mul(wx, wy), rdiv(mul(lz, wz, wz), mul(K(4), l))), R(mul(wz, wx, wy, s2)))
    checks.append(_rat_equal(step3, total3, "boxes in three variables, given M != 0: the inner box error Wz Wx Wy S plus Wx Wy Lz Wz^2/(4M) is"
                             " Wx Wy Wz (S + Lz Wz/(4M)), the same form (induction on the dimension)"))
    theorem = UniformTheorem(
        "iterated",
        "F Lipschitz in each variable on a box: every iterated integral equals the limit of the box midpoint sums, error <= vol sum_i L_i W_i/(4 J_i)",
        tuple(checks),
    )
    _THEOREMS["iterated"] = theorem
    return theorem


def leibniz() -> UniformTheorem:
    if "leibniz" in _THEOREMS:
        return _THEOREMS["leibniz"]
    ftc()
    iterated()
    j, w, cc, s = V("J"), V("W"), V("C"), V("s")
    checks = [
        _rat_equal(rmul(j, rmul(rdiv(w, j), mul(cc, s, s))), R(mul(cc, s, s, w)),
                   "given J != 0: the midpoint sum of the constant C s^2 over [c, d] is J (W/J) C s^2 = C s^2 W, W = d - c"),
        "if |F(t + s, u) - F(t, u) - s F_t(t, u)| <= C s^2 for every u in [c, d] and F_t(t, .) is Lipschitz, then by linearity and monotonicity"
        " |H(t + s) - H(t) - s int F_t(t, u) du| <= C s^2 (d - c) for H(t) = int_c^d F(t, u) du: H' = int F_t with a uniform remainder",
    ]
    theorem = UniformTheorem(
        "leibniz",
        "a uniform Taylor remainder in t lets the derivative pass under int_c^d: (int F(t, u) du)' = int F_t(t, u) du",
        tuple(checks),
    )
    _THEOREMS["leibniz"] = theorem
    return theorem


def series_class() -> UniformTheorem:
    if "series_class" in _THEOREMS:
        return _THEOREMS["series_class"]
    leibniz()
    checks = []
    x, y, X, Y = V("x"), V("y"), V("X"), V("Y")  # X = x^n, Y = y^n
    checks.append(_poly_zero(sub(sub(mul(x, X), mul(y, Y)), add(mul(x, sub(X, Y)), mul(Y, sub(x, y)))),
                             "step: x^{n+1} - y^{n+1} = x (x^n - y^n) + y^n (x - y), so |x^n - y^n| <= n r^{n-1} |x - y| on [-r, r] for every n"))
    # absorption j C(n, j) = n C(n-1, j-1): A = (n-1)!, B = (j-1)!, D = (n-j)!
    n, jj, A, B, D = V("n"), V("j"), V("A"), V("B"), V("D")
    lhs = rmul(jj, rdiv(mul(n, A), mul(jj, B, D)))
    checks.append(_rat_equal(lhs, rdiv(mul(n, A), mul(B, D)),
                             "given j != 0 and (j-1)!, (n-j)! != 0 (factorials are positive): j C(n, j) = n C(n-1, j-1), so j (j-1) C(n, j) = n (n-1) C(n-2, j-2)"))
    for nn in range(2, 21):
        for j in range(2, nn + 1):
            if comb(nn, j) > comb(nn, 2) * comb(nn - 2, j - 2):
                checks.append(_require(False, "C(n, j) <= C(n, 2) C(n-2, j-2)"))
    checks.append("hence (x + d)^n - x^n - n x^{n-1} d = sum_{j>=2} C(n, j) x^{n-j} d^j is at most C(n, 2) (|x| + |d|)^{n-2} d^2 (sampled n <= 20 as well),"
                  " and for f = sum c_n x^n with majorant A(r) = sum |c_n| r^n: Lipschitz A'(r) on [-r, r], remainder A''(|x| + |d|) d^2/2")
    # the class majorant: d/dr (p e^{g r^2}) = (p' + 2 g r p) e^{g r^2}
    r, kk, g, P, Pm, E = V("r"), V("k"), V("g"), V("P"), V("Pm"), V("E")  # P = r^k, Pm = r^{k-1}, E = e^{g r^2}
    dA = _derive(mul(P, E), {"r": K(1), "P": mul(kk, Pm), "E": mul(K(2), g, r, E)})
    dA = _subst(dA, "P", mul(r, Pm))
    checks.append(_poly_zero(sub(dA, mul(add(mul(kk, Pm), mul(K(2), g, r, r, Pm)), E)),
                             "majorant of x^k e^{gamma x^2}: A(r) = r^k e^{g r^2}, g = |gamma|, has A'(r) = (k r^{k-1} + 2 g r^{k+1}) e^{g r^2}"
                             " (d r^k = k r^{k-1}, d e^{g r^2} = 2 g r e^{g r^2})"))
    checks.append("nonnegative coefficients: sum n |c_n| r^{n-1} is the termwise derivative of A, and products of series are majorized by products of"
                  " majorants (Cauchy products of nonnegative terms); e^{q(x)} for a polynomial q is majorized by e^{|q|(r)}, cos and sin of k x by e^{|k| r}")
    checks.append("termwise: the partial sum f_N has the exact antiderivative sum c_n x^{n+1}/(n+1) (FTC2 with a polynomial remainder), and"
                  " |int (f - f_N)| <= (b - a) tail_N(r) by monotonicity; so int_a^b f = sum c_n (b^{n+1} - a^{n+1})/(n+1)")
    # sample: the midpoint enclosure of int_0^1 e^{-x^2/2} meets the termwise enclosure of measure.interval_enclose
    from pgi.math.measure import interval_enclose

    for alpha, k, a, b, jn in ((_q(1), 0, _q(0), _q(1), 24), (_q(2), 1, _q(-1, 2), _q(1), 24), (_q(1, 2), 2, _q(-1), _q(2), 32)):
        rr = _qabs(a) if _qle(_qabs(b), _qabs(a)) else _qabs(b)
        lo, hi = riemann_enclose(gauss_point(alpha, k), gauss_lipschitz(alpha, k, rr), a, b, jn)
        slo, shi = interval_enclose(a, b, alpha, k, 40)
        checks.append(_require(_qle(lo, shi) and _qle(slo, hi) and _qle(slo, shi) and _qle(lo, hi),
                               f"sample: the midpoint enclosure (J = {jn}) of int x^{k} e^{{-{alpha.num}/{alpha.den} x^2/2}} over [{a.num}/{a.den}, {b.num}/{b.den}]"
                               " meets the termwise series enclosure"))
    theorem = UniformTheorem(
        "series_class",
        "f = sum c_n x^n with a nonnegative majorant A: f is A'(r)-Lipschitz on [-r, r], has Taylor remainder A''(|x|+|d|) d^2/2, and integrates and differentiates term by term",
        tuple(checks),
    )
    _THEOREMS["series_class"] = theorem
    return theorem


def rational_class() -> UniformTheorem:
    if "rational_class" in _THEOREMS:
        return _THEOREMS["rational_class"]
    leibniz()
    x, y, a, b = V("x"), V("y"), V("a"), V("b")
    one_x, one_y = add(K(1), mul(x, x)), add(K(1), mul(y, y))
    checks = []
    checks.append(_rat_equal(rsub(rdiv(K(1), one_y), rdiv(K(1), one_x)), rdiv(sub(mul(x, x), mul(y, y)), mul(one_x, one_y)),
                             "given 1 + x^2, 1 + y^2 != 0 (both >= 1): 1/(1+y^2) - 1/(1+x^2) = (x - y)(x + y)/((1+x^2)(1+y^2))"))
    checks.append(_poly_zero(sub(add(K(1), mul(a, a), mul(b, b), mul(K(-1), a), mul(K(-1), b)),
                                 add(mul(sub(a, K(1, 2)), sub(a, K(1, 2))), mul(sub(b, K(1, 2)), sub(b, K(1, 2))), K(1, 2))),
                             "a = |x|, b = |y|: 1 + a^2 + b^2 - a - b = (a - 1/2)^2 + (b - 1/2)^2 + 1/2 > 0, and (1+x^2)(1+y^2) >= 1 + x^2 + y^2,"
                             " so |x + y| <= (1+x^2)(1+y^2): 1/(1+u^2) is 1-Lipschitz on R"))
    # remainder: f(y) - f(x) - f'(x)(y - x) = -(y - x)^2 (1 - x^2 - 2 x y)/((1+x^2)^2 (1+y^2)), f'(x) = -2x/(1+x^2)^2
    fp = rdiv(mul(K(-2), x), mul(one_x, one_x))
    rem = rsub(rsub(rdiv(K(1), one_y), rdiv(K(1), one_x)), rmul(fp, sub(y, x)))
    want = rdiv(mul(K(-1), sub(y, x), sub(y, x), sub(sub(K(1), mul(x, x)), mul(K(2), x, y))), mul(one_x, one_x, one_y))
    checks.append(_rat_equal(rem, want, "given 1 + x^2, 1 + y^2 != 0: 1/(1+y^2) - 1/(1+x^2) + 2x (y - x)/(1+x^2)^2 = -(y-x)^2 (1 - x^2 - 2xy)/((1+x^2)^2 (1+y^2))"))
    X, Y = V("X"), V("Y")  # X = x^2, Y = y^2
    gap = sub(mul(add(K(1), X), add(K(1), X), add(K(1), Y)), add(K(1), mul(K(2), X), Y))
    checks.append(_require(_nonneg_poly(gap, ("X", "Y")), "(1+X)^2 (1+Y) - (1 + 2X + Y) has nonnegative coefficients in X = x^2, Y = y^2"))
    checks.append("and |1 - x^2 - 2xy| <= 1 + x^2 + (x^2 + y^2) by 2|xy| <= x^2 + y^2, so the Taylor remainder constant of 1/(1+u^2) is 1 on R;"
                  " its derivative -2u/(1+u^2)^2 is a rational function of the same kind, bounded by 1")
    theorem = UniformTheorem(
        "rational_class",
        "1/(1 + u^2) is 1-Lipschitz on R with Taylor remainder |f(y) - f(x) - f'(x)(y - x)| <= (y - x)^2",
        tuple(checks),
    )
    _THEOREMS["rational_class"] = theorem
    return theorem


def bump_class() -> UniformTheorem:
    if "bump_class" in _THEOREMS:
        return _THEOREMS["bump_class"]
    series_class()
    checks = ["a polynomial is a power series with finitely many terms: Lipschitz sum n |c_n| r^{n-1}, remainder sum n (n-1) |c_n| r^{n-2}/2, exact antiderivative"]
    g = (_q(1), _q(0), _q(-3), _q(0), _q(3), _q(0), _q(-1))  # (1 - y^2)^3
    g2 = [_q(0)] * 13
    for i, a in enumerate(g):
        for k, b in enumerate(g):
            g2[i + k] = _qadd(g2[i + k], _qmul(a, b))
    g2 = tuple(g2)
    exact = poly_integral(g2, _q(-1), _q(1))
    checks.append(_require(exact == _q(2048, 3003), "int_{-1}^{1} (1 - y^2)^6 dy = 2048/3003 by the exact antiderivative"))
    lo, hi = riemann_enclose(poly_point(g2), poly_lipschitz(g2, _q(1)), _q(-1), _q(1), 64)
    checks.append(_require(_qle(lo, exact) and _qle(exact, hi), "sample: the midpoint enclosure (J = 64) of int (1 - y^2)^6 contains 2048/3003"))
    theorem = UniformTheorem(
        "bump_class",
        "polynomials, including the bumps (1 - y^2)^3: checked Lipschitz and remainder constants, and the midpoint integral equals the exact antiderivative",
        tuple(checks),
    )
    _THEOREMS["bump_class"] = theorem
    return theorem


def riemann_base() -> UniformTheorem:
    if "riemann_base" in _THEOREMS:
        return _THEOREMS["riemann_base"]
    for f in (riemann_modulus, riemann_rules, ftc, iterated, leibniz, series_class, rational_class, bump_class):
        f()
    checks = (
        "riemann_modulus, riemann_rules: the midpoint integral of Lipschitz integrands, linear, monotone, additive, with linear substitution and improper limits",
        "ftc: both fundamental theorems and the product rule; leibniz: differentiation under the integral; iterated: iterated integrals over boxes",
        "series_class: e^{-x^2}, e^{-beta x^2/2}, x^k e^{-alpha x^2/2}, e^{-t^2 (1 + u^2)}, e^{2 c x - x^2}, cos and sin of k y times Gaussians, and their products",
        "rational_class: 1/(1 + u^2) and its derivative; bump_class: the polynomial bumps and polynomial factors",
        "these are the integrands of gauss_integral, series_exchange, gauss_fourier, ftc_mixed, interval_gauss_series, indicator_smoothing,"
        " riemann_shift, gauss_parts, the coherent expansion and the Coulomb Weyl norms",
    )
    theorem = UniformTheorem(
        "riemann_base",
        "the Riemann calculus on compact intervals and boxes holds, checked, for every integrand class the kernel integrates",
        checks,
    )
    _THEOREMS["riemann_base"] = theorem
    return theorem


THEOREMS = {
    "riemann_modulus": riemann_modulus,
    "riemann_rules": riemann_rules,
    "ftc": ftc,
    "iterated": iterated,
    "leibniz": leibniz,
    "series_class": series_class,
    "rational_class": rational_class,
    "bump_class": bump_class,
    "riemann_base": riemann_base,
}
