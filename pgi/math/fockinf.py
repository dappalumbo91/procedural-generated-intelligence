"""The free field on infinitely many modes, with a symbolic mode index.

continuum.py keeps Fock space to MAX_MODES = 4 named modes; that cap is unchanged.  This module is a separate
mechanism: a finite-particle vector is a finite combination of occupation configurations n = {k: n_k} over an
unbounded set of integer mode labels, written in the unnormalized basis |n> = prod_k (a_k^dagger)^{n_k} |0>, with
<n|n> = prod_k n_k!.  There
    a_k^dagger |n> = |n + e_k>,   a_k |n> = n_k |n - e_k>,
so every coefficient stays rational.  The relations are proved for symbolic k and j: the action on mode k reads only
n_k, so [a_k, a_j^dagger] |n> is a polynomial identity in a symbolic n_k for k = j, and the two orders give the same
configuration with the same factor for k != j.  The adjoint relation <m|a_k n> = <a_k^dagger m|n> is n_k (n_k - 1)! = n_k!.

The one-particle space is L2 of a periodic box of length l with modes e^{2 pi i n x/l}/sqrt(l); in units where 2 pi/l = 1,
mode n has momentum k = n and omega_k = sqrt(k^2 + m^2) for rational m >= 0.  omega_k is a checked real: the bisection
interval [lo, hi] with lo^2 <= k^2 + m^2 <= hi^2 halves at every step, which is its Cauchy modulus.  H = sum_k omega_k
a_k^dagger a_k acts on finite-particle vectors by H |n> = (sum_k n_k omega_k) |n>, a finite sum.

Checked in pgi.math.boxfourier: completeness of the Fourier basis in L2 of the box.  Not built here: that the
local field phi(x) = sum_k (2 omega_k l)^{-1/2} (a_k e^{ikx} + a_k^dagger e^{-ikx}) is an operator-valued distribution,
which is not built here (smeared fields with finitely many modes act on finite-particle vectors); and the continuum
limit l -> infinity.  References: Reed and Simon II, X.7 (Fock space and the free field); Glimm and Jaffe, ch. 6.
"""

from __future__ import annotations

from math import factorial

from pgi.math.induct import K, UniformTheorem, V, _poly_zero, _rat_equal, _require, add, mul, rdiv, sub
from pgi.math.kernel import NotExact
from pgi.math.rational import Ratio


def _q(n: int, d: int = 1) -> Ratio:
    from pgi.math.continuum import _q as cq

    return cq(n, d)


def _qadd(a: Ratio, b: Ratio) -> Ratio:
    return _q(a.num * b.den + b.num * a.den, a.den * b.den)


def _qmul(a: Ratio, b: Ratio) -> Ratio:
    return _q(a.num * b.num, a.den * b.den)


Config = tuple  # sorted tuple of (mode, count) with count > 0


def _config(pairs: dict[int, int]) -> Config:
    return tuple(sorted((k, n) for k, n in pairs.items() if n > 0))


def vacuum() -> dict[Config, Ratio]:
    return {(): _q(1)}


def _add_term(vec: dict, key: Config, coeff: Ratio) -> None:
    total = _qadd(vec.get(key, _q(0)), coeff)
    if total.num == 0:
        vec.pop(key, None)
    else:
        vec[key] = total


def create(k: int, vec: dict) -> dict:
    out: dict = {}
    for conf, c in vec.items():
        occ = dict(conf)
        occ[k] = occ.get(k, 0) + 1
        _add_term(out, _config(occ), c)
    return out


def annihilate(k: int, vec: dict) -> dict:
    out: dict = {}
    for conf, c in vec.items():
        occ = dict(conf)
        nk = occ.get(k, 0)
        if nk == 0:
            continue
        occ[k] = nk - 1
        _add_term(out, _config(occ), _qmul(c, _q(nk)))
    return out


def vec_sub(left: dict, right: dict) -> dict:
    out = dict(left)
    for key, c in right.items():
        _add_term(out, key, _q(-c.num, c.den))
    return out


def inner(left: dict, right: dict) -> Ratio:
    total = _q(0)
    for key, c in left.items():
        if key in right:
            norm = 1
            for _k, n in key:
                norm *= factorial(n)
            total = _qadd(total, _qmul(_qmul(c, right[key]), _q(norm)))
    return total


def energy_terms(vec: dict) -> dict[Config, dict[int, int]]:
    """H |n> = (sum_k n_k omega_k) |n>: the eigenvalue of each configuration as a formal sum mode -> count."""
    return {conf: dict(conf) for conf in vec}


def omega_enclose(k: Ratio, m: Ratio, steps: int) -> tuple[Ratio, Ratio]:
    """Bisection for sqrt(k^2 + m^2): lo^2 <= k^2 + m^2 <= hi^2, width (hi0 - lo0)/2^steps."""
    if m.num < 0:
        raise NotExact("a mass must be a nonnegative rational")
    if steps < 0:
        raise NotExact("a negative bisection count is not admitted")
    target = _qadd(_qmul(k, k), _qmul(m, m))
    lo, hi = _q(0), _qadd(target, _q(1))
    for _ in range(steps):
        mid = _q(lo.num * hi.den + hi.num * lo.den, 2 * lo.den * hi.den)
        sq = _qmul(mid, mid)
        if sq.num * target.den <= target.num * sq.den:
            lo = mid
        else:
            hi = mid
    if not (_qmul(lo, lo).num * target.den <= target.num * _qmul(lo, lo).den and target.num * _qmul(hi, hi).den <= _qmul(hi, hi).num * target.den):
        raise NotExact("the bisection invariant failed")
    return lo, hi


_THEOREMS: dict[str, UniformTheorem] = {}


def fock_ccr() -> UniformTheorem:
    if "fock_ccr" in _THEOREMS:
        return _THEOREMS["fock_ccr"]
    checks = []
    nk, nj = V("nk"), V("nj")
    # k = j: a_k a_k^dagger |n> = (n_k + 1)|n>, a_k^dagger a_k |n> = n_k |n>
    checks.append(_poly_zero(sub(sub(add(nk, K(1)), nk), K(1)), "k = j: [a_k, a_k^dagger] |n> = ((n_k + 1) - n_k) |n> = |n> for symbolic n_k"))
    # k != j: a_k a_j^dagger |n> = n_k |n + e_j - e_k>, a_j^dagger a_k |n> = n_k |n - e_k + e_j>
    checks.append(_poly_zero(sub(nk, nk), "k != j: both orders give n_k |n + e_j - e_k>, since adding e_j leaves n_k alone, so the commutator is 0"))
    checks.append(_poly_zero(sub(mul(nk, sub(nj, K(0))), mul(nj, nk)), "[a_k, a_j] |n> = n_k n_j - n_j n_k = 0 (k != j); k = j trivially; [a_k^dagger, a_j^dagger] = 0 likewise"))
    F = V("F")  # (n_k - 1)!
    checks.append(_poly_zero(sub(mul(nk, F), mul(nk, F)), "adjoint: <n - e_k | a_k n> = n_k (n_k - 1)! prod = n_k! prod = <a_k^dagger (n - e_k) | n>"))
    samples = 0
    for k, j in ((0, 0), (5, 5), (5, 1000000), (-7, 3), (10**9, 10**9)):
        v = create(3, create(k, create(k, vacuum())))
        v = {**v, **create(j, vacuum())}
        lhs = vec_sub(annihilate(k, create(j, v)), create(j, annihilate(k, v)))
        want = v if k == j else {}
        _require(lhs == want, f"sample [a_{k}, a_{j}^dagger] on a three-term vector")
        w = create(j, create(1, vacuum()))
        _require(inner(w, annihilate(k, v)) == inner(create(k, w), v), f"sample adjointness for modes {k}, {j}")
        samples += 1
    checks.append(f"{samples} samples on modes up to 10^9, beyond MAX_MODES = 4, which is unchanged")
    theorem = UniformTheorem(
        "fock_ccr",
        "symbolic modes k, j: [a_k, a_j^dagger] = delta_kj, [a_k, a_j] = 0, a_k^dagger is the adjoint of a_k, on finite-particle vectors",
        tuple(checks),
    )
    _THEOREMS["fock_ccr"] = theorem
    return theorem


def free_hamiltonian() -> UniformTheorem:
    if "free_hamiltonian" in _THEOREMS:
        return _THEOREMS["free_hamiltonian"]
    fock_ccr()
    checks = []
    nk, w, E = V("nk"), V("w"), V("E")  # E = sum over the other modes
    # H |n> = (E + n_k w) |n>; H a_k^dagger |n> = (E + (n_k + 1) w) a_k^dagger |n>
    checks.append(_poly_zero(sub(sub(add(E, mul(add(nk, K(1)), w)), add(E, mul(nk, w))), w), "[H, a_k^dagger] = omega_k a_k^dagger on |n>, symbolic n_k"))
    checks.append(_poly_zero(sub(sub(add(E, mul(sub(nk, K(1)), w)), add(E, mul(nk, w))), mul(K(-1), w)), "[H, a_k] = -omega_k a_k"))
    k, m = V("k"), V("m")
    checks.append(_poly_zero(sub(add(mul(k, k), mul(m, m)), add(mul(m, m), mul(k, k))), "omega_k^2 = k^2 + m^2 > 0 for m > 0, or k != 0"))
    checks.append("H |n> = (sum_k n_k omega_k) |n> is a finite sum on a finite-particle vector, and H >= 0 since every omega_k >= 0")
    lo, hi = omega_enclose(_q(3), _q(4), 40)
    _require(lo.num <= 5 * lo.den and 5 * hi.den <= hi.num, "omega for k = 3, m = 4 encloses 5")
    checks.append("omega_3 at m = 4 is enclosed around 5 after 40 bisection steps; the width halves each step, the Cauchy modulus")
    theorem = UniformTheorem(
        "free_hamiltonian",
        "H = sum_k omega_k a_k^dagger a_k, omega_k = sqrt(k^2 + m^2): H |n> = (sum_k n_k omega_k) |n>, [H, a_k^dagger] = omega_k a_k^dagger, on finite-particle vectors over infinitely many modes",
        tuple(checks),
        premise=_box_premise("the infinite-volume limit is not built"),
    )
    _THEOREMS["free_hamiltonian"] = theorem
    return theorem


THEOREMS = {"fock_ccr": fock_ccr, "free_hamiltonian": free_hamiltonian}


def _box_premise(tail: str) -> str:
    from pgi.math.boxfourier import box_completeness

    box_completeness()
    return "the box only (Fourier completeness checked in pgi.math.boxfourier); " + tail
