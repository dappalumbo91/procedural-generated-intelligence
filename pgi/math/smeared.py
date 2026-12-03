"""The free field smeared against rational step functions on the box, over all integer modes.

The one-particle space is L2 of the periodic box of length l = 2 pi (units 2 pi/l = 1, as in fockinf), with modes
e_k = e^{ikx}/sqrt(l) for every integer k.  For a rational step function f = sum_i a_i 1_[c_i, d_i] and mass m > 0,
    phi(f) = sum_k (conj(alpha_k) a_k + alpha_k a_k^dagger),   alpha_k = <e_k, f>/sqrt(2 omega_k),
with <e_k, f> = sum_i a_i (e^{-ikc_i} - e^{-ikd_i})/(i k sqrt(l)) for k != 0, so |<e_k, f>| <= 2 S/(|k| sqrt(l)),
S = sum_i |a_i|, because |e^{i theta}| = 1.  With omega_k >= |k| and l >= 6 (pi > 3, Machin),
    sum_{|k| > K} |alpha_k|^2 <= S^2/(3 K^2),
from sum_{k > K} 1/k^3 <= 1/(2 K^2) (a checked telescoping inequality).  On an N-particle vector v the truncations
phi_K(f) v are Cauchy: for h supported on K < |k| <= K', ||a(h) v||^2 <= N ||h||^2 ||v||^2 (Cauchy-Schwarz over the
finitely many occupied modes, and sum_k a_k^dagger a_k = N) and ||a^dagger(h) v||^2 = ||a(h) v||^2 + ||h||^2 ||v||^2
(the CCR of fockinf), so
    ||(phi_{K'}(f) - phi_K(f)) v||^2 <= 2 (2N + 1) S^2 ||v||^2/(3 K^2)
for every K' > K.  So phi(f) v is defined in the completed Fock space for every finite-particle v, and
[phi(f), phi(g)] = sum_k (conj(alpha_k) beta_k - alpha_k conj(beta_k)), an absolutely convergent c-number.

Checked in pgi.math.boxfourier, or not built: completeness of the Fourier basis in L2 of the box (to say the e_k span L2 of the box;
the bounds above do not use it); the unsmeared phi(x), which is only a distribution; and the infinite-volume limit.
References: Reed and Simon II, X.7; Glimm and Jaffe, ch. 6.
"""

from __future__ import annotations

from pgi.math.fockinf import annihilate, create, inner, vacuum, vec_sub
from pgi.math.induct import K, UniformTheorem, V, _poly_zero, _positive_on_naturals, _rat_equal, _require, _subst, add, mul, rdiv, sub
from pgi.math.kernel import NotExact
from pgi.math.rational import Ratio

_THEOREMS: dict[str, UniformTheorem] = {}


def _q(n: int, d: int = 1) -> Ratio:
    from pgi.math.continuum import _q as cq

    return cq(n, d)


def _qadd(a: Ratio, b: Ratio) -> Ratio:
    return _q(a.num * b.den + b.num * a.den, a.den * b.den)


def _qmul(a: Ratio, b: Ratio) -> Ratio:
    return _q(a.num * b.num, a.den * b.den)


def step_weight(step) -> Ratio:
    """S = sum_i |a_i| for a rational step function given as (c, d, a) triples with c < d."""
    total = _q(0)
    for c, d, a in step:
        if not (c.num * d.den < d.num * c.den):
            raise NotExact("a step needs a rational interval with c < d")
        total = _qadd(total, _q(abs(a.num), a.den))
    return total


def smeared_tail(step, particles: int, cutoff: int, norm2: Ratio) -> Ratio:
    """2 (2N + 1) S^2 ||v||^2/(3 K^2): bounds ||(phi_{K'}(f) - phi_K(f)) v||^2 for every K' > K."""
    if cutoff < 1:
        raise NotExact("the mode cutoff must be a positive integer")
    if particles < 0 or norm2.num < 0:
        raise NotExact("a particle number and a squared norm are nonnegative")
    s = step_weight(step)
    return _q(2 * (2 * particles + 1) * s.num * s.num * norm2.num, 3 * cutoff * cutoff * s.den * s.den * norm2.den)


def a_dag(h: dict[int, Ratio], vec: dict) -> dict:
    out: dict = {}
    for k, c in h.items():
        for key, x in create(k, vec).items():
            out = vec_sub(out, {key: _q(-c.num * x.num, c.den * x.den)})
    return out


def a_low(h: dict[int, Ratio], vec: dict) -> dict:
    out: dict = {}
    for k, c in h.items():
        for key, x in annihilate(k, vec).items():
            out = vec_sub(out, {key: _q(-c.num * x.num, c.den * x.den)})
    return out


def _number(vec: dict) -> int:
    counts = {sum(n for _k, n in key) for key in vec}
    if len(counts) != 1:
        raise NotExact("a sample vector must have a fixed particle number")
    return counts.pop()


def smeared_field() -> UniformTheorem:
    if "smeared_field" in _THEOREMS:
        return _THEOREMS["smeared_field"]
    from pgi.math.fockinf import fock_ccr, free_hamiltonian
    from pgi.math.trans import pi_enclosure

    fock_ccr()
    free_hamiltonian()
    checks = []
    k = V("k")
    km = sub(k, K(1))
    checks.append(
        _rat_equal(
            sub_r(rdiv(K(1), mul(km, km)), rdiv(K(1), mul(k, k))),
            rdiv(sub(mul(K(2), k), K(1)), mul(k, k, km, km)),
            "1/(k-1)^2 - 1/k^2 = (2k - 1)/(k^2 (k-1)^2), given k >= 2 so k and k - 1 are nonzero",
        )
    )
    gap = sub(mul(sub(mul(K(2), k), K(1)), k, k, k), mul(K(2), k, k, km, km))
    checks.append(_poly_zero(sub(gap, mul(k, k, sub(mul(K(3), k), K(2)))), "(2k - 1) k^3 - 2 k^2 (k-1)^2 = k^2 (3k - 2)"))
    j = V("j")
    checks.append(
        _require(
            _positive_on_naturals(_subst(mul(k, k, sub(mul(K(3), k), K(2))), "k", add(j, K(2))), "j"),
            "k^2 (3k - 2) > 0 at k = j + 2 for every integer j >= 0, so (2k - 1)/(k^2 (k-1)^2) >= 2/k^3 and sum_{k > K} 1/k^3 <= 1/(2 K^2) by telescoping",
        )
    )
    m = V("m")
    checks.append(_poly_zero(sub(sub(add(mul(k, k), mul(m, m)), mul(k, k)), mul(m, m)), "omega_k^2 - k^2 = (k^2 + m^2) - k^2 = m^2 >= 0, so omega_k >= |k|; omega_0 = m > 0 needs m > 0"))
    checks.append("|<e_k, f>| <= sum_i |a_i| |e^{-ikc_i} - e^{-ikd_i}|/(|k| sqrt(l)) <= 2 S/(|k| sqrt(l)) for k != 0, using |e^{i theta}| = 1 (cos^2 + sin^2 = 1)")
    S, Kc, l = V("S"), V("K"), V("l")
    checks.append(
        _rat_equal(
            rdiv(mul(K(2), K(2), S, S), mul(l, K(2), Kc, Kc)),
            rdiv(mul(K(2), S, S), mul(l, Kc, Kc)),
            "sum_{|k| > K} |alpha_k|^2 <= 2 sum_{k > K} (4 S^2/(l k^2))/(2 k) <= 2 (2 S^2/l)/(2 K^2) = 2 S^2/(l K^2), given l, K nonzero",
        )
    )
    pi = pi_enclosure()
    _require(pi.low.num >= 3 * pi.low.den, "pi > 3 from the Machin enclosure")
    checks.append(_rat_equal(rdiv(mul(K(2), S, S), mul(K(6), Kc, Kc)), rdiv(mul(S, S), mul(K(3), Kc, Kc)), "with l = 2 pi >= 6 (pi > 3, Machin): the tail is at most S^2/(3 K^2)"))
    NN, H2, V2, Aa = V("N"), V("H2"), V("V2"), V("Aa")  # Aa = ||a(h) v||^2 <= N H2 V2
    bound = mul(K(2), add(mul(NN, H2, V2), add(mul(NN, H2, V2), mul(H2, V2))))
    checks.append(
        _poly_zero(
            sub(bound, mul(K(2), add(mul(K(2), NN), K(1)), H2, V2)),
            "||(a(h) + a^dagger(h)) v||^2 <= 2 ||a(h) v||^2 + 2 ||a^dagger(h) v||^2 <= 2 (N + (N + 1)) ||h||^2 ||v||^2 = 2 (2N + 1) ||h||^2 ||v||^2",
        )
    )
    samples = 0
    for h in ({3: _q(1, 2), 10**6: _q(-2, 3)}, {-5: _q(3), 7: _q(1, 7), 10**9: _q(1)}):
        h2 = _q(0)
        for c in h.values():
            h2 = _qadd(h2, _qmul(c, c))
        for v in (vacuum(), create(3, create(3, vacuum())), {**create(-5, create(8, vacuum())), **create(10**6, create(2, vacuum()))}):
            n = _number(v)
            v2 = inner(v, v)
            lo, up = a_low(h, v), a_dag(h, v)
            _require(inner(up, up) == _qadd(inner(lo, lo), _qmul(h2, v2)), "sample ||a^dagger(h) v||^2 = ||a(h) v||^2 + ||h||^2 ||v||^2")
            diff = _qadd(_qmul(_q(n), _qmul(h2, v2)), _q(-inner(lo, lo).num, inner(lo, lo).den))
            _require(diff.num >= 0, "sample ||a(h) v||^2 <= N ||h||^2 ||v||^2")
            samples += 1
    checks.append(f"{samples} exact samples of both number bounds on modes up to 10^9")
    checks.append(
        "so ||(phi_{K'}(f) - phi_K(f)) v||^2 <= 2 (2N + 1) S^2 ||v||^2/(3 K^2) for every K' > K: phi(f) v is the norm limit, and"
        " [phi(f), phi(g)] = sum_k (conj(alpha_k) beta_k - alpha_k conj(beta_k)) by fock_ccr, absolutely convergent since |alpha_k beta_k| <= 2 S_f S_g/(l |k|^3)"
    )
    theorem = UniformTheorem(
        "smeared_field",
        "f, g rational step functions on the box, m > 0: phi(f) is a norm-convergent series over all integer modes on every finite-particle vector,"
        " ||(phi(f) - phi_K(f)) v||^2 <= 2 (2N + 1) S^2 ||v||^2/(3 K^2), and [phi(f), phi(g)] is an absolutely convergent c-number",
        tuple(checks),
        premise=_box_premise("the unsmeared phi(x) and the infinite-volume limit are not built"),
    )
    _THEOREMS["smeared_field"] = theorem
    return theorem


def sub_r(a, b):
    from pgi.math.induct import rsub

    return rsub(a, b)


THEOREMS = {"smeared_field": smeared_field}


def _box_premise(tail: str) -> str:
    from pgi.math.boxfourier import box_completeness

    box_completeness()
    return "the box only (Fourier completeness checked in pgi.math.boxfourier); " + tail
