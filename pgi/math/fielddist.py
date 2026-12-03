"""The free field phi(x) on the box as an operator-valued distribution, and why it is not an operator.

Box of length l = 2 pi, modes e_k = e^{ikx}/sqrt(l) for every integer k, omega_k = sqrt(k^2 + m^2), m > 0 (fockinf,
smeared).  Formally phi(x) = sum_k (2 omega_k l)^{-1/2} (a_k e^{ikx} + a_k^dagger e^{-ikx}).

As a distribution.  For a test function f, phi(f) = int phi(x) f(x) dx = sum_k (conj(alpha_k) a_k + alpha_k a_k^dagger) with
alpha_k = <e_k, f>/sqrt(2 omega_k).  Orthonormality of the e_k (int_0^l e^{i(k-j)x} dx = l delta_kj, from e^{2 pi i n} = 1)
gives Bessel's inequality sum_k |<e_k, f>|^2 <= ||f||^2 from 0 <= ||f - sum_{|k| <= K} <e_k, f> e_k||^2, and omega_k >= m
gives sum_k |alpha_k|^2 <= ||f||^2/(2m).  With the number bounds of smeared,
    ||phi(f) v||^2 <= (2N + 1) ||f||^2 ||v||^2/m   for every N-particle vector v,
so f -> phi(f) v is linear and continuous in the L2 norm of f, hence in the topology of smooth test functions: phi is an
operator-valued distribution on finite-particle vectors.  For a rational step function f, ||f||^2 is an exact rational.
Each mode solves the Klein-Gordon equation: (d_t^2 - d_x^2 + m^2) e^{+-i(kx - omega_k t)} = (k^2 + m^2 - omega_k^2) e = 0.

Not an operator.  phi(x) Omega would have ||phi_K(x) Omega||^2 = sum_{|k| <= K} 1/(2 omega_k l), and omega_k <= |k| + m
with l <= 8 (pi < 4) gives at least (1/8) sum_{k=1}^{K} 1/(k + M), M >= m an integer, which is unbounded: each block
k in (2^i, 2^{i+1}] of the harmonic sum contributes at least 1/2.  So the vacuum is not in the domain of phi(x), and
phi(x) exists only smeared.

Not built: the infinite-volume limit l -> oo (the continuum Fock space and Lorentz covariance), and fields with
interaction.  References: Reed and Simon II, X.7; Glimm and Jaffe, ch. 6; Wightman and Garding (1964).
"""

from __future__ import annotations

from pgi.math.induct import K, UniformTheorem, V, _poly_zero, _rat_equal, _require, add, mul, rdiv, rmul, rsub, sub
from pgi.math.kernel import NotExact
from pgi.math.rational import Ratio

_THEOREMS: dict[str, UniformTheorem] = {}


def _q(n: int, d: int = 1) -> Ratio:
    from pgi.math.continuum import _q as cq

    return cq(n, d)


def field_bound(step, particles: int, norm2: Ratio, mass: Ratio) -> Ratio:
    """(2N + 1) ||f||^2 ||v||^2/m: bounds ||phi(f) v||^2, f a rational step function on the box."""
    from pgi.math.measure import step_norm2_refined

    if mass.num <= 0:
        raise NotExact("the distribution bound needs a mass m > 0")
    if particles < 0 or norm2.num < 0:
        raise NotExact("a particle number and a squared norm are nonnegative")
    for c, d, _a in step:
        if c.num < 0 or d.num > 6 * d.den:
            raise NotExact("a test function must lie in the box [0, 6], inside [0, 2 pi]")
    f2 = step_norm2_refined(step)
    num = (2 * particles + 1) * f2.num * norm2.num * mass.den
    den = f2.den * norm2.den * mass.num
    return _q(num, den)


def point_norm_lower(mass: Ratio, cutoff: int) -> Ratio:
    """A rational lower bound on ||phi_K(x) Omega||^2: (1/8) sum_{k=1}^{K} 1/(k + M), M = ceil(m)."""
    if mass.num < 0:
        raise NotExact("a mass must be a nonnegative rational")
    if cutoff < 1:
        raise NotExact("the mode cutoff must be a positive integer")
    big = -(-mass.num // mass.den)
    num, den = 0, 1
    for k in range(1, cutoff + 1):
        num, den = num * (k + big) + den, den * (k + big)
    return _q(num, 8 * den)


def field_distribution() -> UniformTheorem:
    if "field_distribution" in _THEOREMS:
        return _THEOREMS["field_distribution"]
    from pgi.math.expreal import _qle
    from pgi.math.smeared import smeared_field
    from pgi.math.trans import pi_enclosure

    smeared_field()
    checks = []
    F2, C, Ck = V("F2"), V("C"), V("Ck")  # ||f||^2, sum |c_k|^2 over |k| <= K, with <f, sum c_k e_k> = sum |c_k|^2
    checks.append(
        _poly_zero(
            sub(add(F2, mul(K(-2), C), C), sub(F2, C)),
            "||f - sum c_k e_k||^2 = ||f||^2 - 2 sum |c_k|^2 + sum |c_k|^2 = ||f||^2 - sum |c_k|^2 >= 0, by orthonormality: Bessel's inequality for every K",
        )
    )
    checks.append("orthonormality: int_0^l e^{i(k-j)x} dx = l for k = j and (e^{i(k-j) l} - 1)/(i(k-j)) = 0 for k != j, since e^{2 pi i n} = 1 (divisor k - j nonzero)")
    m, H2, F, NN, V2 = V("m"), V("H2"), V("F"), V("N"), V("V2")
    checks.append(
        _rat_equal(
            rmul(rmul(K(2), add(mul(K(2), NN), K(1))), rmul(rdiv(F, mul(K(2), m)), V2)),
            rdiv(mul(add(mul(K(2), NN), K(1)), F, V2), m),
            "2 (2N + 1) ||alpha||^2 ||v||^2 <= 2 (2N + 1) (||f||^2/(2m)) ||v||^2 = (2N + 1) ||f||^2 ||v||^2/m, given m > 0",
        )
    )
    checks.append("so f -> phi(f) v is linear and bounded in ||f||, hence continuous on smooth test functions: an operator-valued distribution on finite-particle vectors")
    kk, w, t, x = V("k"), V("w"), V("t"), V("x")
    # e = exp(i (k x - w t)): d_t e = -i w e, d_x e = i k e, so (d_t^2 - d_x^2 + m^2) e = (-w^2 + k^2 + m^2) e
    kg = add(mul(K(-1), w, w), mul(kk, kk), mul(m, m))
    checks.append(_poly_zero(_subst_omega(kg), "(d_t^2 - d_x^2 + m^2) e^{i(kx - omega t)} = (k^2 + m^2 - omega^2) e^{...} = 0 at omega^2 = k^2 + m^2: each mode solves Klein-Gordon"))
    checks.append(
        _poly_zero(
            sub(sub(mul(add(kk, m), add(kk, m)), add(mul(kk, kk), mul(m, m))), mul(K(2), kk, m)),
            "(|k| + m)^2 - (k^2 + m^2) = 2 |k| m >= 0, so omega_k <= |k| + m",
        )
    )
    P = V("P")  # P = 2^i
    checks.append(
        _rat_equal(
            rmul(P, rdiv(K(1), mul(K(2), P))),
            rdiv(K(1), K(2)),
            "the 2^i terms 1/k with 2^i < k <= 2^{i+1} are each >= 1/2^{i+1}, so the block sum is >= 2^i/2^{i+1} = 1/2 (2^i nonzero): the harmonic sum is unbounded",
        )
    )
    pi = pi_enclosure()
    _require(_qle(pi.high, _q(4)), "pi < 4 from the Machin enclosure, so l = 2 pi <= 8")
    low = point_norm_lower(_q(1), 1000)
    checks.append(_require(_qle(_q(3, 4), low), "sample m = 1: ||phi_K(x) Omega||^2 >= 3/4 at K = 1000, and the lower bound grows without limit in K"))
    step = ((_q(0), _q(1), _q(2)), (_q(1, 2), _q(3), _q(-1)))
    checks.append(_require(field_bound(step, 1, _q(1), _q(1, 2)) == _q(27), "sample: f = 2 on [0, 1] - 1 on [1/2, 3], ||f||^2 = 9/2, N = 1, m = 1/2: ||phi(f) v||^2 <= 3 * (9/2) * 2 = 27 ||v||^2"))
    theorem = UniformTheorem(
        "field_distribution",
        "m > 0: phi(f) = int phi(x) f(x) dx is defined on finite-particle vectors for every f in L2 of the box with ||phi(f) v||^2 <= (2N + 1) ||f||^2 ||v||^2/m,"
        " so phi is an operator-valued distribution; phi(x) itself has the vacuum outside its domain, and each mode solves Klein-Gordon",
        tuple(checks),
        premise="the box only; the infinite-volume limit and interacting fields are not built",
    )
    _THEOREMS["field_distribution"] = theorem
    return theorem


def _subst_omega(poly):
    from pgi.math.induct import _subst

    k, m = V("k"), V("m")
    # replace w^2 by k^2 + m^2: poly is linear in w^2 here, so substitute w -> formal root by expanding w*w
    w2 = add(mul(k, k), mul(m, m))
    out = K(0)
    for monom, coeff in poly.terms:
        names = poly.names
        term = K(1)
        from pgi.math.poly import const_poly

        term = const_poly(coeff)
        for j, e in enumerate(monom):
            if names[j] == "w":
                if e % 2:
                    raise NotExact("odd power of omega")
                for _ in range(e // 2):
                    term = mul(term, w2)
            else:
                for _ in range(e):
                    term = mul(term, V(names[j]))
        out = add(out, term)
    return out


THEOREMS = {"field_distribution": field_distribution}
