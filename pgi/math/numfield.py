"""Exact arithmetic in a simple algebraic number field Q(α).

A field element is the coordinate tuple of a polynomial of degree less than
n in α, where α is a root of a primitive irreducible integer polynomial of
degree n. Addition, multiplication, and inversion stay in that basis and are
kept only when they are exact. A square root is kept only when it also lies
in Q(α), which is checked by solving s^2 = n in the coordinates and
multiplying back.

The field trace of a coordinate tuple is the trace of multiplication by that
element, computed from Newton-Girard power sums of the roots. When an
irreducible splits completely over the reals, the sum of a field element
over all of its real embeddings equals that trace and is rational.

Isolating intervals from the algebraic kernel decide the sign of a field
element at one real embedding. No limit is raised: a resultant, a
multiplication matrix, or a coordinate polynomial that would exceed the
standing algebraic degree cap stays outside.
"""

from __future__ import annotations

from dataclasses import dataclass
from math import gcd
from typing import Iterable, Sequence

from pgi.math.algebraic import (
    POLY_DEGREE_LIMIT,
    AlgebraicReal,
    Poly,
    RatPoly,
    _add_rat,
    _divmod_rat,
    _mul_int,
    _possible_rational_roots,
    _q,
    _qadd,
    _qcmp,
    _qdiv,
    _qinv,
    _qmul,
    _qneg,
    _qsub,
    _to_rat,
    _trim_int,
    _trim_rat,
    degree,
    eval_int,
    from_ratio_coeffs,
    integer_poly,
    primitive,
    real_root_count,
    show_poly,
)
from pgi.math.algfield import interval_of
from pgi.math.cnum import show_ratio
from pgi.math.kernel import KernelError, NotExact
from pgi.math.poly import (
    MPoly,
    const_poly,
    mpoly_add,
    mpoly_eq,
    mpoly_mul,
    mpoly_neg,
    mpoly_smul,
    mpoly_sub,
    var_poly,
    zero_poly,
)
from pgi.math.rational import Ratio


_ZERO = Ratio(0, 1)
_ONE = Ratio(1, 1)
_NEG_ONE = Ratio(-1, 1)

# The number of unknowns in a field square-root search. A Hermitian
# spectrum of size 8 could in principle need eight coordinates, but the
# resultant tower for that many quadrics is not kept exact here.
SQRT_UNKNOWN_LIMIT = 4


def _deg_rat(poly: RatPoly) -> int:
    poly = _trim_rat(poly)
    if poly == (_ZERO,):
        return -1
    return len(poly) - 1


def _scale_rat(poly: RatPoly, scale: Ratio) -> RatPoly:
    return _trim_rat(tuple(_qmul(coeff, scale) for coeff in poly))


def _pad(coords: Sequence[Ratio], size: int) -> tuple[Ratio, ...]:
    items = list(coords)
    if len(items) > size:
        raise KernelError("a field element exceeded the basis length")
    while len(items) < size:
        items.append(_ZERO)
    return tuple(items)


def _coords_zero(coords: Sequence[Ratio]) -> bool:
    return all(coeff.num == 0 for coeff in coords)


def _coords_eq(left: Sequence[Ratio], right: Sequence[Ratio]) -> bool:
    size = max(len(left), len(right))
    left_p = _pad(left, size)
    right_p = _pad(right, size)
    return left_p == right_p


def require_minpoly(poly: Poly) -> Poly:
    """A primitive irreducible integer polynomial of degree at least 2."""

    poly = primitive(_trim_int(poly))
    n = degree(poly)
    if n < 2:
        raise NotExact("a number field here has degree at least two")
    if n > POLY_DEGREE_LIMIT:
        raise NotExact("this number-field degree exceeds the algebraic limit")
    from pgi.math.algebraic import _irreducible

    if not _irreducible(poly):
        raise NotExact("this number-field polynomial is not irreducible")
    if leading_int(poly) < 0:
        poly = tuple(-coeff for coeff in poly)
        poly = _trim_int(poly)
    return poly


def leading_int(poly: Poly) -> int:
    poly = _trim_int(poly)
    return poly[-1] if poly != (0,) else 0


def monic_rat(poly: Poly) -> RatPoly:
    poly = _trim_int(poly)
    lead = poly[-1]
    if lead == 0:
        raise KernelError("a zero leading coefficient is not monic")
    return tuple(_q(coeff, lead) for coeff in poly)


def field_add(left: Sequence[Ratio], right: Sequence[Ratio], minpoly: Poly) -> tuple[Ratio, ...]:
    n = degree(minpoly)
    left_p = _pad(left, n)
    right_p = _pad(right, n)
    return tuple(_qadd(left_p[i], right_p[i]) for i in range(n))


def field_sub(left: Sequence[Ratio], right: Sequence[Ratio], minpoly: Poly) -> tuple[Ratio, ...]:
    return field_add(left, tuple(_qneg(coeff) for coeff in right), minpoly)


def field_neg(coords: Sequence[Ratio], minpoly: Poly) -> tuple[Ratio, ...]:
    n = degree(minpoly)
    return tuple(_qneg(coeff) for coeff in _pad(coords, n))


def field_scale(coords: Sequence[Ratio], scale: Ratio, minpoly: Poly) -> tuple[Ratio, ...]:
    n = degree(minpoly)
    return tuple(_qmul(coeff, scale) for coeff in _pad(coords, n))


def field_reduce(coords: Sequence[Ratio], minpoly: Poly) -> tuple[Ratio, ...]:
    """Reduce a possibly longer coordinate list modulo the minimal polynomial."""

    n = degree(minpoly)
    monic = monic_rat(minpoly)
    items = list(coords)
    if not items:
        return _pad((), n)
    for k in range(len(items) - 1, n - 1, -1):
        coeff = items[k]
        if coeff.num == 0:
            continue
        # x^k = x^{k-n} * x^n = x^{k-n} * (-sum_{i<n} monic[i] x^i)
        for i in range(n):
            index = k - n + i
            while index >= len(items):
                items.append(_ZERO)
            items[index] = _qsub(items[index], _qmul(coeff, monic[i]))
        items[k] = _ZERO
    return _pad(items[:n], n)


def field_mul(left: Sequence[Ratio], right: Sequence[Ratio], minpoly: Poly) -> tuple[Ratio, ...]:
    n = degree(minpoly)
    left_p = _pad(left, n)
    right_p = _pad(right, n)
    acc = [_ZERO] * (2 * n - 1)
    for i, a in enumerate(left_p):
        if a.num == 0:
            continue
        for j, b in enumerate(right_p):
            if b.num == 0:
                continue
            acc[i + j] = _qadd(acc[i + j], _qmul(a, b))
    return field_reduce(acc, minpoly)


def field_pow(coords: Sequence[Ratio], exponent: int, minpoly: Poly) -> tuple[Ratio, ...]:
    if exponent < 0:
        return field_pow(field_inv(coords, minpoly), -exponent, minpoly)
    n = degree(minpoly)
    result = _pad((_ONE,), n)
    base = _pad(coords, n)
    exp = exponent
    while exp:
        if exp & 1:
            result = field_mul(result, base, minpoly)
        exp //= 2
        if exp:
            base = field_mul(base, base, minpoly)
    return result


def _egcd_rat(left: RatPoly, right: RatPoly) -> tuple[RatPoly, RatPoly, RatPoly]:
    """Return (g, u, v) with u left + v right = g, g monic when nonzero."""

    s0, s1 = (_ONE,), (_ZERO,)
    t0, t1 = (_ZERO,), (_ONE,)
    r0, r1 = _trim_rat(left), _trim_rat(right)
    steps = 0
    while _deg_rat(r1) >= 0:
        steps += 1
        if steps > POLY_DEGREE_LIMIT * 4 + 8:
            raise NotExact("this field inverse exceeded the algebraic limit")
        quot, rem = _divmod_rat(r0, r1)
        r0, r1 = r1, rem
        s0, s1 = s1, _add_rat(s0, _scale_rat(_mul_ratpoly(quot, s1), _NEG_ONE))
        t0, t1 = t1, _add_rat(t0, _scale_rat(_mul_ratpoly(quot, t1), _NEG_ONE))
    if _deg_rat(r0) < 0:
        return (_ZERO,), s0, t0
    lead = r0[-1]
    inv = _qinv(lead)
    return _scale_rat(r0, inv), _scale_rat(s0, inv), _scale_rat(t0, inv)


def _mul_ratpoly(left: RatPoly, right: RatPoly) -> RatPoly:
    if left == (_ZERO,) or right == (_ZERO,):
        return (_ZERO,)
    acc = [_ZERO] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        if a.num == 0:
            continue
        for j, b in enumerate(right):
            if b.num == 0:
                continue
            acc[i + j] = _qadd(acc[i + j], _qmul(a, b))
    return _trim_rat(acc)


def field_inv(coords: Sequence[Ratio], minpoly: Poly) -> tuple[Ratio, ...]:
    n = degree(minpoly)
    element = _trim_rat(_pad(coords, n))
    if element == (_ZERO,):
        raise NotExact("division by zero")
    gcd_poly, u, _v = _egcd_rat(element, monic_rat(minpoly))
    if _deg_rat(gcd_poly) != 0:
        raise NotExact("this field element has no inverse")
    # gcd was made monic, so gcd = 1 and u is the inverse, reduced.
    return field_reduce(u, minpoly)


def field_div(left: Sequence[Ratio], right: Sequence[Ratio], minpoly: Poly) -> tuple[Ratio, ...]:
    return field_mul(left, field_inv(right, minpoly), minpoly)


def mul_matrix(coords: Sequence[Ratio], minpoly: Poly) -> tuple[tuple[Ratio, ...], ...]:
    """The matrix of multiplication by this element on the power basis."""

    n = degree(minpoly)
    element = _pad(coords, n)
    rows = []
    basis = _pad((_ONE,), n)
    for _ in range(n):
        image = field_mul(element, basis, minpoly)
        rows.append(image)
        # Next basis vector is α * current.
        shifted = (_ZERO,) + basis
        basis = field_reduce(shifted, minpoly)
    # rows[j] is the image of α^j, as coordinates (row-vector). For a
    # column-style matrix M with M e_j = image(α^j), columns are those images.
    columns = rows
    return tuple(tuple(columns[j][i] for j in range(n)) for i in range(n))


def _det_ratio_matrix(matrix: Sequence[Sequence[Ratio]]) -> Ratio:
    n = len(matrix)
    if n == 0:
        return _ONE
    # Bareiss over Q.
    work = [list(row) for row in matrix]
    sign = 1
    denom = _ONE
    for pivot_index in range(n):
        pivot_row = None
        for row in range(pivot_index, n):
            if work[row][pivot_index].num != 0:
                pivot_row = row
                break
        if pivot_row is None:
            return _ZERO
        if pivot_row != pivot_index:
            work[pivot_index], work[pivot_row] = work[pivot_row], work[pivot_index]
            sign = -sign
        pivot = work[pivot_index][pivot_index]
        for row in range(pivot_index + 1, n):
            for col in range(pivot_index + 1, n):
                numerator = _qsub(_qmul(pivot, work[row][col]), _qmul(work[row][pivot_index], work[pivot_index][col]))
                if pivot_index == 0:
                    work[row][col] = numerator
                else:
                    work[row][col] = _qdiv(numerator, denom)
            work[row][pivot_index] = _ZERO
        denom = pivot
    det = work[n - 1][n - 1]
    return det if sign > 0 else _qneg(det)


def minpoly_of_element(coords: Sequence[Ratio], minpoly: Poly) -> Poly:
    """A primitive polynomial that vanishes at this field element (the charpoly of multiplication)."""

    n = degree(minpoly)
    matrix = mul_matrix(coords, minpoly)
    # Fadeev-LeVerrier for det(tI - M), monic, constant term first.
    identity = [[_ONE if i == j else _ZERO for j in range(n)] for i in range(n)]
    # Coefficients via expansion of the characteristic polynomial using
    # Newton / Fadeev: let A_0 = 0, c_n = 1, A_k = M (A_{k-1} + c_{n-k+1} I),
    # c_{n-k} = -tr(A_k)/k.
    acc = [[_ZERO for _ in range(n)] for _ in range(n)]
    coeffs: list[Ratio] = []
    for k in range(1, n + 1):
        # acc = M @ (acc + c I) with c the previously appended coefficient,
        # starting from acc = 0 so the first step is acc = M.
        if k == 1:
            stepped = [row[:] for row in matrix]
        else:
            shift = [[_qadd(acc[i][j], _qmul(coeffs[-1], identity[i][j])) for j in range(n)] for i in range(n)]
            stepped = [[_ZERO for _ in range(n)] for _ in range(n)]
            for i in range(n):
                for j in range(n):
                    total = _ZERO
                    for r in range(n):
                        total = _qadd(total, _qmul(matrix[i][r], shift[r][j]))
                    stepped[i][j] = total
        acc = stepped
        trace = _ZERO
        for i in range(n):
            trace = _qadd(trace, acc[i][i])
        coeff = _qneg(_qdiv(trace, _q(k, 1)))
        coeffs.append(coeff)
    rat = tuple(reversed(coeffs)) + (_ONE,)
    return primitive(from_ratio_coeffs(rat))


def power_sums(minpoly: Poly, upto: int) -> tuple[Ratio, ...]:
    """Newton-Girard power sums p_k = Tr(α^k) for k = 0..upto."""

    n = degree(minpoly)
    monic = monic_rat(minpoly)
    # monic = a0 + a1 x + ... + 1 x^n; Newton uses a_j = monic[n-j] for the
    # monic form x^n + A_{n-1} x^{n-1} + ... + A_0, so A_j = monic[j].
    # Standard: x^n + A_{n-1} x^{n-1} + ... + A_0 = 0, A_j = monic[j].
    sums = [_q(n, 1)]  # p_0 = n
    for k in range(1, upto + 1):
        total = _ZERO
        # For 1 <= k <= n: p_k + A_{n-1} p_{k-1} + ... + A_{n-k+1} p_1 + k A_{n-k} = 0
        # For k > n: p_k + A_{n-1} p_{k-1} + ... + A_0 p_{k-n} = 0
        if k <= n:
            for j in range(1, k):
                # A_{n-j} = monic[n-j]
                total = _qadd(total, _qmul(monic[n - j], sums[k - j]))
            total = _qadd(total, _qmul(_q(k, 1), monic[n - k]))
            sums.append(_qneg(total))
        else:
            for j in range(n):
                total = _qadd(total, _qmul(monic[j], sums[k - n + j]))
            # p_k + A_{n-1} p_{k-1} + ... + A_0 p_{k-n} = 0
            # A_j = monic[j], term A_j p_{k-n+j} wait:
            # A_{n-1} p_{k-1} + A_{n-2} p_{k-2} + ... + A_0 p_{k-n}
            total = _ZERO
            for j in range(n):
                total = _qadd(total, _qmul(monic[j], sums[k - n + j]))
            sums.append(_qneg(total))
    return tuple(sums)


def field_trace(coords: Sequence[Ratio], minpoly: Poly) -> Ratio:
    n = degree(minpoly)
    element = _pad(coords, n)
    sums = power_sums(minpoly, n - 1)
    total = _ZERO
    for k, coeff in enumerate(element):
        if coeff.num == 0:
            continue
        total = _qadd(total, _qmul(coeff, sums[k]))
    return total


def _interval_add(left: tuple[Ratio, Ratio], right: tuple[Ratio, Ratio]) -> tuple[Ratio, Ratio]:
    return _qadd(left[0], right[0]), _qadd(left[1], right[1])


def _interval_mul(left: tuple[Ratio, Ratio], right: tuple[Ratio, Ratio]) -> tuple[Ratio, Ratio]:
    corners = (
        _qmul(left[0], right[0]),
        _qmul(left[0], right[1]),
        _qmul(left[1], right[0]),
        _qmul(left[1], right[1]),
    )
    low = corners[0]
    high = corners[0]
    for value in corners[1:]:
        if _qcmp(value, low) < 0:
            low = value
        if _qcmp(value, high) > 0:
            high = value
    return low, high


def field_interval(coords: Sequence[Ratio], minpoly: Poly, index: int, steps: int) -> tuple[Ratio, Ratio]:
    n = degree(minpoly)
    element = _pad(coords, n)
    bounds = interval_of(AlgebraicReal(require_minpoly(minpoly) if degree(minpoly) >= 2 else minpoly, index), steps)
    # Horner evaluation on the isolating interval.
    acc: tuple[Ratio, Ratio] | None = None
    for coeff in reversed(element):
        const = (coeff, coeff)
        if acc is None:
            acc = const
        else:
            acc = _interval_add(_interval_mul(acc, bounds), const)
    if acc is None:
        return _ZERO, _ZERO
    return acc


def field_sign_at(coords: Sequence[Ratio], minpoly: Poly, index: int) -> int:
    if _coords_zero(coords):
        return 0
    for steps in (16, 32, 48, 64, 96, 128, 192, 256):
        low, high = field_interval(coords, minpoly, index, steps)
        if _qcmp(high, _ZERO) < 0:
            return -1
        if _qcmp(low, _ZERO) > 0:
            return 1
    raise NotExact("the sign of this field element at this embedding stays uncertain")


def _height_search(target: Sequence[Ratio], minpoly: Poly, bound: int) -> tuple[Ratio, ...] | None:
    n = degree(minpoly)
    if n > SQRT_UNKNOWN_LIMIT:
        return None
    # Search small-height coordinates and verify s^2 = target exactly.
    from itertools import product

    candidates: list[Ratio] = [_ZERO]
    for den in range(1, bound + 1):
        for num in range(-bound, bound + 1):
            if num == 0:
                continue
            if gcd(abs(num), den) != 1:
                continue
            candidates.append(_q(num, den))
    # The constant term may as well run over the full list; skip the
    # all-zero tuple.
    for values in product(candidates, repeat=n):
        if _coords_zero(values):
            continue
        square = field_mul(values, values, minpoly)
        if _coords_eq(square, target):
            return _pad(values, n)
    return None


def _as_univariate(poly: MPoly, main: str) -> list[MPoly]:
    """Coefficient list, constant term first, in the remaining variables."""

    if main not in poly.names:
        return [poly]
    index = poly.names.index(main)
    rest_names = tuple(name for name in poly.names if name != main)
    buckets: dict[int, dict[tuple[int, ...], Ratio]] = {}
    for monom, coeff in poly.terms:
        exp = monom[index]
        rest = tuple(monom[i] for i in range(len(monom)) if i != index)
        buckets.setdefault(exp, {})
        buckets[exp][rest] = _qadd(buckets[exp].get(rest, _ZERO), coeff)
    if not buckets:
        return [zero_poly(rest_names)]
    top = max(buckets)
    coeffs: list[MPoly] = []
    for exp in range(top + 1):
        terms = buckets.get(exp, {})
        if not terms:
            coeffs.append(zero_poly(rest_names))
        else:
            items = tuple(sorted(((monom, coeff) for monom, coeff in terms.items() if coeff.num != 0), key=lambda item: item[0]))
            coeffs.append(MPoly(rest_names, items) if items else zero_poly(rest_names))
    return coeffs


def _from_coeff_list(names: tuple[str, ...], main: str, coeffs: Sequence[MPoly]) -> MPoly:
    acc = zero_poly(names)
    power = const_poly(_ONE, names)
    var = var_poly(main, names)
    for coeff in coeffs:
        # coeff lives on names without main, or already on names.
        lifted = _lift_names(coeff, names)
        acc = mpoly_add(acc, mpoly_mul(lifted, power))
        power = mpoly_mul(power, var)
    return acc


def _lift_names(poly: MPoly, names: tuple[str, ...]) -> MPoly:
    if poly.names == names:
        return poly
    if not poly.terms:
        return zero_poly(names)
    index = {name: i for i, name in enumerate(names)}
    acc: dict[tuple[int, ...], Ratio] = {}
    for monom, coeff in poly.terms:
        new = [0] * len(names)
        for name, exp in zip(poly.names, monom):
            new[index[name]] = exp
        key = tuple(new)
        acc[key] = _qadd(acc.get(key, _ZERO), coeff)
    items = tuple(sorted(((monom, coeff) for monom, coeff in acc.items() if coeff.num != 0), key=lambda item: item[0]))
    return MPoly(names, items) if items else zero_poly(names)


def _mpoly_det(matrix: Sequence[Sequence[MPoly]]) -> MPoly:
    n = len(matrix)
    if n == 0:
        return const_poly(_ONE)
    if n == 1:
        return matrix[0][0]
    names = matrix[0][0].names
    if n == 2:
        return mpoly_sub(mpoly_mul(matrix[0][0], matrix[1][1]), mpoly_mul(matrix[0][1], matrix[1][0]))
    total = zero_poly(names)
    for j, entry in enumerate(matrix[0]):
        if not entry.terms:
            continue
        minor = [[matrix[i][k] for k in range(n) if k != j] for i in range(1, n)]
        term = mpoly_mul(entry, _mpoly_det(minor))
        total = mpoly_add(total, term) if j % 2 == 0 else mpoly_sub(total, term)
    return total


def _resultant_mpoly(left: MPoly, right: MPoly, main: str) -> MPoly:
    """Resultant of two multivariate polynomials with respect to one variable."""

    left_c = _as_univariate(left, main)
    right_c = _as_univariate(right, main)
    if len(left_c) == 1 and not left_c[0].terms:
        return zero_poly(tuple(name for name in left.names if name != main))
    if len(right_c) == 1 and not right_c[0].terms:
        return zero_poly(tuple(name for name in left.names if name != main))
    df = len(left_c) - 1
    dg = len(right_c) - 1
    if dg == 0:
        # Res(f, constant) = constant^{deg f}
        acc = const_poly(_ONE, right_c[0].names)
        for _ in range(df):
            acc = mpoly_mul(acc, right_c[0])
        return acc
    if df == 0:
        acc = const_poly(_ONE, left_c[0].names)
        for _ in range(dg):
            acc = mpoly_mul(acc, left_c[0])
        return acc
    size = df + dg
    rest = tuple(name for name in left.names if name != main)
    zero = zero_poly(rest)
    # Align coefficient names.
    left_c = [_lift_names(coeff, rest) for coeff in left_c]
    right_c = [_lift_names(coeff, rest) for coeff in right_c]
    matrix = [[zero for _ in range(size)] for _ in range(size)]
    for row in range(dg):
        for col, coeff in enumerate(left_c):
            if row + col < size:
                matrix[row][row + col] = coeff
    for row in range(df):
        for col, coeff in enumerate(right_c):
            if row + col < size:
                matrix[dg + row][row + col] = coeff
    return _mpoly_det(matrix)


def _mpoly_as_univariate_int(poly: MPoly, name: str) -> Poly:
    """Convert a univariate MPoly to a primitive integer polynomial."""

    coeffs = _as_univariate(poly, name)
    rats: list[Ratio] = []
    for coeff in coeffs:
        if not coeff.is_constant:
            raise NotExact("this eliminant was not univariate")
        rats.append(coeff.constant() if coeff.terms else _ZERO)
    return primitive(from_ratio_coeffs(tuple(rats) if rats else (_ZERO,)))


def _rational_roots_of_mpoly(poly: MPoly, name: str) -> tuple[Ratio, ...]:
    if not poly.terms:
        raise NotExact("this eliminant vanished identically")
    integer = _mpoly_as_univariate_int(poly, name)
    if degree(integer) <= 0:
        if integer == (0,):
            raise NotExact("this eliminant vanished identically")
        return ()
    found: list[Ratio] = []
    for root in _possible_rational_roots(integer):
        if eval_int(integer, root).num == 0:
            found.append(root)
    return tuple(found)


def _equation_polys(target: Sequence[Ratio], minpoly: Poly) -> tuple[MPoly, ...]:
    """The coordinate polynomials of s^2 - target, in unknowns x0, x1, ..."""

    n = degree(minpoly)
    names = tuple(f"x{i}" for i in range(n))
    # s = x0 + x1 α + ... as an MPoly-valued field element? Build s^2 by
    # bilinear combination with the structure constants of field_mul.
    # structure[i][j] = coordinates of α^i * α^j, already reduced.
    basis_prod: list[list[tuple[Ratio, ...]]] = []
    for i in range(n):
        row = []
        left = tuple(_ONE if k == i else _ZERO for k in range(n))
        for j in range(n):
            right = tuple(_ONE if k == j else _ZERO for k in range(n))
            row.append(field_mul(left, right, minpoly))
        basis_prod.append(row)
    # (s^2)_k = sum_{i,j} x_i x_j (α^i α^j)_k
    eqs: list[MPoly] = []
    target_p = _pad(target, n)
    for k in range(n):
        acc = zero_poly(names)
        for i in range(n):
            for j in range(n):
                coeff = basis_prod[i][j][k]
                if coeff.num == 0:
                    continue
                term = mpoly_smul(coeff, mpoly_mul(var_poly(names[i], names), var_poly(names[j], names)))
                acc = mpoly_add(acc, term)
        acc = mpoly_sub(acc, const_poly(target_p[k], names))
        eqs.append(acc)
    return tuple(eqs)


def _solve_square_resultants(target: Sequence[Ratio], minpoly: Poly) -> tuple[Ratio, ...] | None:
    n = degree(minpoly)
    if n > SQRT_UNKNOWN_LIMIT:
        return None
    eqs = list(_equation_polys(target, minpoly))
    names = tuple(f"x{i}" for i in range(n))
    # Eliminate x0, then x1, ... until a univariate in the last variable.
    remaining = list(eqs)
    for idx in range(n - 1):
        main = names[idx]
        nonzero = [poly for poly in remaining if any(name == main and monom[poly.names.index(main)] for monom, _ in ((p[0], p[1]) for p in []) ) or True]
        # Keep polynomials that involve main, plus those that do not.
        involve = []
        free = []
        for poly in remaining:
            if main in poly.names and any(monom[poly.names.index(main)] > 0 for monom, _coeff in poly.terms):
                involve.append(poly)
            else:
                free.append(poly)
        if len(involve) < 2:
            # Need two polynomials in the current variable. If only one,
            # the system may be underdetermined; refuse rather than guess.
            return None
        next_remaining = list(free)
        head = involve[0]
        for other in involve[1:]:
            try:
                res = _resultant_mpoly(head, other, main)
            except (NotExact, KernelError, ValueError):
                return None
            next_remaining.append(res)
        remaining = next_remaining
    # A univariate in names[n-1], or a constant.
    last = names[-1]
    univariates = []
    for poly in remaining:
        if not poly.terms:
            continue
        try:
            univariates.append(poly)
        except NotExact:
            return None
    if not univariates:
        return None
    # Prefer a genuine univariate in the last variable.
    roots: tuple[Ratio, ...] | None = None
    for poly in univariates:
        try:
            found = _rational_roots_of_mpoly(poly, last) if last in poly.names or (len(poly.names) == 1) else ()
        except NotExact:
            if poly.is_constant and poly.constant().num != 0:
                return None
            continue
        if found:
            roots = found
            break
    if not roots:
        # Constant nonzero means no solution; constant zero is degenerate.
        return None
    # Back-substitute through the original equations for each candidate.
    return _back_substitute(eqs, names, last, roots, target, minpoly)


def _eval_mpoly(poly: MPoly, values: dict[str, Ratio]) -> Ratio:
    total = _ZERO
    for monom, coeff in poly.terms:
        term = coeff
        for name, exp in zip(poly.names, monom):
            if exp == 0:
                continue
            value = values[name]
            for _ in range(exp):
                term = _qmul(term, value)
        total = _qadd(total, term)
    return total


def _back_substitute(
    eqs: Sequence[MPoly],
    names: tuple[str, ...],
    last: str,
    last_roots: Sequence[Ratio],
    target: Sequence[Ratio],
    minpoly: Poly,
) -> tuple[Ratio, ...] | None:
    n = len(names)
    # Recursively assign rational values of decreasing variables by
    # specializing equations and taking rational roots.
    def search(assigned: dict[str, Ratio], depth: int) -> tuple[Ratio, ...] | None:
        if depth < 0:
            coords = tuple(assigned[name] for name in names)
            if _coords_eq(field_mul(coords, coords, minpoly), target):
                return coords
            return None
        name = names[depth]
        if name in assigned:
            return search(assigned, depth - 1)
        # Specialize remaining equations.
        candidates: list[Ratio] = []
        for poly in eqs:
            specialized_terms: dict[tuple[int, ...], Ratio] = {}
            rest_names = []
            # Evaluate known variables, keep unknown including `name`.
            known_factor_ok = True
            acc_terms: list[tuple[tuple[int, ...], Ratio]] = []
            kept_names = tuple(n_ for n_ in poly.names if n_ not in assigned)
            if not kept_names:
                # Fully specialized: must vanish.
                if _eval_mpoly(poly, assigned).num != 0:
                    return None
                continue
            # Build specialized polynomial in kept_names.
            buckets: dict[tuple[int, ...], Ratio] = {}
            for monom, coeff in poly.terms:
                term = coeff
                new_monom = []
                for n_, exp in zip(poly.names, monom):
                    if n_ in assigned:
                        value = assigned[n_]
                        for _ in range(exp):
                            term = _qmul(term, value)
                    else:
                        new_monom.append(exp)
                key = tuple(new_monom)
                buckets[key] = _qadd(buckets.get(key, _ZERO), term)
            items = tuple(sorted(((monom, coeff) for monom, coeff in buckets.items() if coeff.num != 0), key=lambda item: item[0]))
            if not items:
                continue
            specialized = MPoly(kept_names, items)
            if kept_names == (name,) or (name in kept_names and all(n_ == name or True for n_ in kept_names) and set(kept_names) <= {name}):
                try:
                    for root in _rational_roots_of_mpoly(specialized, name):
                        if root not in candidates:
                            candidates.append(root)
                except NotExact:
                    continue
        if not candidates:
            # Last-ditch: if only one unknown and we already have last_roots
            # when depth is the last index.
            if name == last:
                candidates = list(last_roots)
            else:
                return None
        for root in candidates:
            assigned[name] = root
            found = search(assigned, depth - 1)
            if found is not None:
                return found
            del assigned[name]
        return None

    for root in last_roots:
        found = search({last: root}, n - 1)
        if found is not None:
            return found
    return None


def field_sqrt(coords: Sequence[Ratio], minpoly: Poly) -> tuple[Ratio, ...]:
    """A square root of this field element, when it lies in the same field."""

    n = degree(minpoly)
    target = _pad(coords, n)
    if _coords_zero(target):
        return _pad((), n)
    # Fast exact search for small-height solutions, then a resultant solver.
    found = _height_search(target, minpoly, bound=6)
    if found is None:
        found = _solve_square_resultants(target, minpoly)
    if found is None:
        raise NotExact("this field element has no square root in the coefficient field")
    if not _coords_eq(field_mul(found, found, minpoly), target):
        raise KernelError("a field square root did not square back to the radicand")
    return found


def show_field_at(coords: Sequence[Ratio], minpoly: Poly, index: int) -> str:
    n = degree(minpoly)
    element = _pad(coords, n)
    root = f"root({show_poly(minpoly)}, {index})"
    parts: list[str] = []
    for k, coeff in enumerate(element):
        if coeff.num == 0:
            continue
        if k == 0:
            rad = ""
        elif k == 1:
            rad = root
        else:
            rad = f"{root}^{k}"
        if rad == "":
            text = show_ratio(coeff)
        elif coeff == _ONE:
            text = rad
        elif coeff == _NEG_ONE:
            text = "-" + rad
        else:
            text = show_ratio(coeff) + " * " + rad
        parts.append(text)
    if not parts:
        return "0"
    out = parts[0]
    for part in parts[1:]:
        if part.startswith("-"):
            out += " - " + part[1:]
        else:
            out += " + " + part
    return out


def generator_coords(minpoly: Poly) -> tuple[Ratio, ...]:
    n = degree(minpoly)
    return tuple(_ONE if i == 1 else _ZERO for i in range(n))


def one_coords(minpoly: Poly) -> tuple[Ratio, ...]:
    n = degree(minpoly)
    return tuple(_ONE if i == 0 else _ZERO for i in range(n))


def const_coords(value: Ratio, minpoly: Poly) -> tuple[Ratio, ...]:
    n = degree(minpoly)
    return tuple(value if i == 0 else _ZERO for i in range(n))


# ---------------------------------------------------------------------------
# Galois sums and two-embedding composita, used by the spectral path.
# ---------------------------------------------------------------------------


def _minpoly_eq(left: Poly, right: Poly) -> bool:
    return _trim_int(left) == _trim_int(right)


def _real_degree(minpoly: Poly) -> int:
    return real_root_count(minpoly)


@dataclass(frozen=True)
class GaloisSum:
    """rat + sum of field elements at named real embeddings of one minpoly."""

    rat: Ratio
    minpoly: Poly | None
    terms: tuple[tuple[tuple[Ratio, ...], int], ...]

    def __post_init__(self) -> None:
        if self.terms and self.minpoly is None:
            raise KernelError("a Galois sum with terms needs a minimal polynomial")
        if self.minpoly is not None:
            n = degree(self.minpoly)
            for coords, index in self.terms:
                if len(coords) != n:
                    raise KernelError("a Galois term has the wrong basis length")
                if index < 1:
                    raise KernelError("a Galois embedding index starts at 1")


@dataclass(frozen=True)
class Comp2:
    """An element of Q(α, β) for two distinct real embeddings of one minpoly.

    Coordinates are field elements c_j(α) in the expansion sum_{j=0}^{d-2}
    c_j(α) β^j, each c_j a coordinate tuple of length d.
    """

    minpoly: Poly
    index_a: int
    index_b: int
    coeffs: tuple[tuple[Ratio, ...], ...]

    def __post_init__(self) -> None:
        n = degree(self.minpoly)
        if self.index_a == self.index_b:
            raise KernelError("a two-embedding compositum needs distinct embeddings")
        if self.index_a < 1 or self.index_b < 1:
            raise KernelError("a compositum embedding index starts at 1")
        if len(self.coeffs) != n - 1:
            raise KernelError("a compositum has d-1 coefficient slots")
        for item in self.coeffs:
            if len(item) != n:
                raise KernelError("a compositum coefficient has the wrong basis length")


AlgScalar = GaloisSum | Comp2


def _factor_minus_generator(minpoly: Poly) -> tuple[tuple[Ratio, ...], ...]:
    """Coefficients of the monic q(x) = p(x)/(x-α) as field elements, constant first.

    q(x) = x^{d-1} + b_{d-2}(α) x^{d-2} + ... + b_0(α).
    Returned as (b_0, b_1, ..., b_{d-2}), each a coordinate tuple, plus the
    implicit leading 1 which is not stored.
    """

    n = degree(minpoly)
    monic = monic_rat(minpoly)
    # Synthetic division of monic p by (x-α).
    # b_{d-1} = 1 (leading of q), not stored as a field tuple of the q coeffs
    # of degree d-1.
    # Recurrence: b_k = monic[k+1] + α * b_{k+1}, k = d-2, ..., 0.
    alpha = generator_coords(minpoly)
    b_high = one_coords(minpoly)  # coefficient of x^{d-1} in q, = 1
    stored: list[tuple[Ratio, ...]] = []
    current = b_high
    for k in range(n - 2, -1, -1):
        const = const_coords(monic[k + 1], minpoly)
        current = field_add(const, field_mul(alpha, current, minpoly), minpoly)
        stored.append(current)
    stored.reverse()  # b_0, ..., b_{d-2}
    return tuple(stored)


def _reduce_beta_power(power: int, q_coeffs: Sequence[tuple[Ratio, ...]], minpoly: Poly) -> tuple[tuple[Ratio, ...], ...]:
    """α-coordinates of the basis expansion of β^power, length d-1 (coeffs of 1,β,...,β^{d-2})."""

    n = degree(minpoly)
    # Start from β^0 = 1.
    acc = [const_coords(_ONE if j == 0 else _ZERO, minpoly) if False else None for j in range(n - 1)]
    state = [const_coords(_ZERO, minpoly) for _ in range(n - 1)]
    state[0] = const_coords(_ONE, minpoly)
    for _ in range(power):
        # Multiply by β: (c0 + c1 β + ... + c_{d-2} β^{d-2}) * β
        # = c0 β + c1 β^2 + ... + c_{d-3} β^{d-2} + c_{d-2} β^{d-1}
        # β^{d-1} = - (b0 + b1 β + ... + b_{d-2} β^{d-2})
        high = state[-1]
        nxt = [const_coords(_ZERO, minpoly) for _ in range(n - 1)]
        for j in range(n - 2):
            nxt[j + 1] = field_add(nxt[j + 1], state[j], minpoly)
        # subtract high * b_j from slot j
        for j, b_j in enumerate(q_coeffs):
            nxt[j] = field_sub(nxt[j], field_mul(high, b_j, minpoly), minpoly)
        state = nxt
    return tuple(state)


def comp2_from_product(
    left: Sequence[Ratio],
    right: Sequence[Ratio],
    minpoly: Poly,
    index_a: int,
    index_b: int,
) -> Comp2:
    """The product f(α) g(β) in Q(α, β)."""

    n = degree(minpoly)
    q_coeffs = _factor_minus_generator(minpoly)
    # g(β) = sum_k right[k] β^k, reduce to degree <= d-2.
    acc = [const_coords(_ZERO, minpoly) for _ in range(n - 1)]
    right_p = _pad(right, n)
    for k, coeff in enumerate(right_p):
        if coeff.num == 0:
            continue
        powers = _reduce_beta_power(k, q_coeffs, minpoly)
        scale = const_coords(coeff, minpoly)
        for j in range(n - 1):
            acc[j] = field_add(acc[j], field_mul(scale, powers[j], minpoly), minpoly)
    # Multiply each coefficient by f(α).
    left_p = _pad(left, n)
    coeffs = tuple(field_mul(left_p, item, minpoly) for item in acc)
    return Comp2(minpoly, index_a, index_b, coeffs)


def comp2_zero(minpoly: Poly, index_a: int, index_b: int) -> Comp2:
    n = degree(minpoly)
    zeros = tuple(const_coords(_ZERO, minpoly) for _ in range(n - 1))
    return Comp2(minpoly, index_a, index_b, zeros)


def comp2_add(left: Comp2, right: Comp2) -> Comp2:
    if not _minpoly_eq(left.minpoly, right.minpoly):
        raise NotExact("these compositum elements lie in different fields")
    if left.index_a != right.index_a or left.index_b != right.index_b:
        # Swap of (a,b) would require swapping the presentation; refuse.
        raise NotExact("these compositum elements use different embeddings")
    coeffs = tuple(field_add(a, b, left.minpoly) for a, b in zip(left.coeffs, right.coeffs))
    return Comp2(left.minpoly, left.index_a, left.index_b, coeffs)


def comp2_neg(value: Comp2) -> Comp2:
    coeffs = tuple(field_neg(item, value.minpoly) for item in value.coeffs)
    return Comp2(value.minpoly, value.index_a, value.index_b, coeffs)


def comp2_scale(value: Comp2, scale: Ratio) -> Comp2:
    coeffs = tuple(field_scale(item, scale, value.minpoly) for item in value.coeffs)
    return Comp2(value.minpoly, value.index_a, value.index_b, coeffs)


def comp2_is_zero(value: Comp2) -> bool:
    return all(_coords_zero(item) for item in value.coeffs)


def comp2_as_ratio(value: Comp2) -> Ratio | None:
    """A rational if the compositum element is a rational in Q."""

    if not all(_coords_zero(item) for item in value.coeffs[1:]):
        return None
    const = value.coeffs[0]
    if not all(coeff.num == 0 for coeff in const[1:]):
        return None
    return const[0]


def galois_normalize(value: GaloisSum) -> GaloisSum:
    if not value.terms:
        return GaloisSum(value.rat, None, ())
    minpoly = value.minpoly
    assert minpoly is not None
    n = degree(minpoly)
    buckets: dict[int, list[Ratio]] = {}
    for coords, index in value.terms:
        padded = list(_pad(coords, n))
        if index in buckets:
            buckets[index] = [_qadd(buckets[index][i], padded[i]) for i in range(n)]
        else:
            buckets[index] = padded
    # Drop zeros, and lift a constant field element c + 0*α + ... to a rational.
    # A constant is the same at every embedding, so it does not need a root label.
    rat = value.rat
    leftover: list[tuple[tuple[Ratio, ...], int]] = []
    for index, coords in sorted(buckets.items()):
        if _coords_zero(coords):
            continue
        if all(coeff.num == 0 for coeff in coords[1:]):
            rat = _qadd(rat, coords[0])
        else:
            leftover.append((tuple(coords), index))
    items = tuple(leftover)
    if not items:
        return GaloisSum(rat, None, ())
    value = GaloisSum(rat, minpoly, items)
    # Collapse a complete split orbit with identical coordinates to a trace.
    if _real_degree(minpoly) == n:
        indices = tuple(index for _coords, index in items)
        if indices == tuple(range(1, n + 1)):
            first = items[0][0]
            if all(_coords_eq(coords, first) for coords, _index in items):
                return GaloisSum(_qadd(rat, field_trace(first, minpoly)), None, ())
    return GaloisSum(rat, minpoly, items)


def galois_embed(coords: Sequence[Ratio], minpoly: Poly, index: int) -> GaloisSum:
    n = degree(minpoly)
    element = _pad(coords, n)
    if _coords_zero(element[1:]) and True:
        # A constant field element is the same rational at every embedding.
        if all(coeff.num == 0 for coeff in element[1:]):
            return GaloisSum(element[0], None, ())
    return galois_normalize(GaloisSum(_ZERO, minpoly, ((element, index),)))


def galois_from_ratio(value: Ratio) -> GaloisSum:
    return GaloisSum(value, None, ())


def galois_is_zero(value: GaloisSum) -> bool:
    value = galois_normalize(value)
    return value.rat.num == 0 and not value.terms


def galois_as_ratio(value: GaloisSum) -> Ratio | None:
    value = galois_normalize(value)
    if value.terms:
        return None
    return value.rat


def galois_add(left: GaloisSum, right: GaloisSum) -> GaloisSum:
    if left.terms and right.terms and left.minpoly is not None and right.minpoly is not None:
        if not _minpoly_eq(left.minpoly, right.minpoly):
            raise NotExact("these algebraic embeddings lie in different fields")
        return galois_normalize(
            GaloisSum(_qadd(left.rat, right.rat), left.minpoly, left.terms + right.terms)
        )
    if left.terms:
        return galois_normalize(GaloisSum(_qadd(left.rat, right.rat), left.minpoly, left.terms))
    if right.terms:
        return galois_normalize(GaloisSum(_qadd(left.rat, right.rat), right.minpoly, right.terms))
    return GaloisSum(_qadd(left.rat, right.rat), None, ())


def galois_neg(value: GaloisSum) -> GaloisSum:
    terms = tuple((tuple(_qneg(coeff) for coeff in coords), index) for coords, index in value.terms)
    return galois_normalize(GaloisSum(_qneg(value.rat), value.minpoly, terms))


def galois_scale(value: GaloisSum, scale: Ratio) -> GaloisSum:
    if scale.num == 0:
        return GaloisSum(_ZERO, None, ())
    terms = tuple((tuple(_qmul(coeff, scale) for coeff in coords), index) for coords, index in value.terms)
    return galois_normalize(GaloisSum(_qmul(value.rat, scale), value.minpoly, terms))


def _term_mul(
    left: tuple[tuple[Ratio, ...], int],
    right: tuple[tuple[Ratio, ...], int],
    minpoly: Poly,
) -> GaloisSum | Comp2:
    lcoords, lindex = left
    rcoords, rindex = right
    if lindex == rindex:
        return galois_embed(field_mul(lcoords, rcoords, minpoly), minpoly, lindex)
    return comp2_from_product(lcoords, rcoords, minpoly, lindex, rindex)


def galois_mul(left: GaloisSum, right: GaloisSum):
    left = galois_normalize(left)
    right = galois_normalize(right)
    # (r + sum f_i) (s + sum g_j) = r s + r sum g + s sum f + sum f_i g_j
    acc_g: GaloisSum = GaloisSum(_qmul(left.rat, right.rat), None, ())
    acc_c: Comp2 | None = None
    if left.terms:
        acc_g = galois_add(acc_g, galois_scale(GaloisSum(_ZERO, left.minpoly, left.terms), right.rat))
    if right.terms:
        acc_g = galois_add(acc_g, galois_scale(GaloisSum(_ZERO, right.minpoly, right.terms), left.rat))
    if left.terms and right.terms:
        assert left.minpoly is not None and right.minpoly is not None
        if not _minpoly_eq(left.minpoly, right.minpoly):
            raise NotExact("these algebraic embeddings lie in different fields")
        minpoly = left.minpoly
        for lterm in left.terms:
            for rterm in right.terms:
                piece = _term_mul(lterm, rterm, minpoly)
                if isinstance(piece, GaloisSum):
                    acc_g = galois_add(acc_g, piece)
                else:
                    if acc_c is None:
                        acc_c = piece
                    else:
                        if acc_c.index_a == piece.index_a and acc_c.index_b == piece.index_b:
                            acc_c = comp2_add(acc_c, piece)
                        elif acc_c.index_a == piece.index_b and acc_c.index_b == piece.index_a:
                            # f(α)g(β) vs g(α)f(β) is not the same presentation.
                            # The product of swapped embeddings needs a swap
                            # of the Comp2 basis; for spectral U†U the left
                            # index is always the row's column index, so the
                            # pair is consistent. Refuse an unexpected swap.
                            raise NotExact("these compositum products use swapped embeddings")
                        else:
                            raise NotExact("this product mixed more than two embeddings")
    if acc_c is not None:
        # A leftover rational/Galois part plus a compositum cannot be
        # represented in one Comp2 unless the Galois part is a rational
        # that we can add into the constant coefficient.
        ratio = galois_as_ratio(acc_g)
        if ratio is None:
            raise NotExact("this product mixed a compositum with a residual embedding")
        if ratio.num != 0:
            const = list(acc_c.coeffs)
            const[0] = field_add(const[0], const_coords(ratio, acc_c.minpoly), acc_c.minpoly)
            acc_c = Comp2(acc_c.minpoly, acc_c.index_a, acc_c.index_b, tuple(const))
        return acc_c
    return acc_g


def show_galois(value: GaloisSum) -> str:
    value = galois_normalize(value)
    parts: list[str] = []
    if value.rat.num != 0:
        parts.append(show_ratio(value.rat))
    if value.minpoly is not None:
        for coords, index in value.terms:
            parts.append(show_field_at(coords, value.minpoly, index))
    if not parts:
        return "0"
    out = parts[0]
    for part in parts[1:]:
        if part.startswith("-"):
            out += " - " + part[1:]
        else:
            out += " + " + part
    return out


def splits_completely(minpoly: Poly) -> bool:
    return real_root_count(minpoly) == degree(minpoly)


def field_is_zero(coords: Sequence[Ratio]) -> bool:
    return _coords_zero(coords)


def field_nullspace(
    matrix: Sequence[Sequence[Sequence[Ratio]]],
    minpoly: Poly,
) -> tuple[tuple[tuple[Ratio, ...], ...], ...]:
    """A basis of the right nullspace of a matrix with entries in Q(α)."""

    n = len(matrix)
    if any(len(row) != n for row in matrix):
        raise KernelError("a field nullspace takes a square matrix")
    rows = [[_pad(matrix[i][j], degree(minpoly)) for j in range(n)] for i in range(n)]
    used: list[int] = []
    rank = 0
    for col in range(n):
        pivot = None
        for i in range(rank, n):
            if not field_is_zero(rows[i][col]):
                pivot = i
                break
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        scale = field_inv(rows[rank][col], minpoly)
        rows[rank] = [field_mul(scale, entry, minpoly) for entry in rows[rank]]
        for i in range(n):
            if i == rank or field_is_zero(rows[i][col]):
                continue
            factor = rows[i][col]
            rows[i] = [
                field_sub(rows[i][j], field_mul(factor, rows[rank][j], minpoly), minpoly)
                for j in range(n)
            ]
        used.append(col)
        rank += 1
        if rank == n:
            break
    pivot_row: dict[int, int] = {}
    for i in range(rank):
        for col in range(n):
            if not field_is_zero(rows[i][col]):
                pivot_row[col] = i
                break
    free = [col for col in range(n) if col not in used]
    if not free:
        return ()
    vectors = []
    for free_col in free:
        entries = [const_coords(_ZERO, minpoly) for _ in range(n)]
        entries[free_col] = one_coords(minpoly)
        for col, i in pivot_row.items():
            entries[col] = field_neg(rows[i][free_col], minpoly)
        vectors.append(tuple(entries))
    return tuple(vectors)


def field_inner(left: Sequence[Sequence[Ratio]], right: Sequence[Sequence[Ratio]], minpoly: Poly) -> tuple[Ratio, ...]:
    """The real inner product of two vectors with entries in Q(α)."""

    if len(left) != len(right):
        raise KernelError("these field vectors have different lengths")
    acc = const_coords(_ZERO, minpoly)
    for a, b in zip(left, right):
        acc = field_add(acc, field_mul(a, b, minpoly), minpoly)
    return acc


def comp2_plus_ratio(value: Comp2, ratio: Ratio) -> Comp2:
    if ratio.num == 0:
        return value
    coeffs = list(value.coeffs)
    coeffs[0] = field_add(coeffs[0], const_coords(ratio, value.minpoly), value.minpoly)
    return Comp2(value.minpoly, value.index_a, value.index_b, tuple(coeffs))


def show_comp2(value: Comp2) -> str:
    ratio = comp2_as_ratio(value)
    if ratio is not None:
        return show_ratio(ratio)
    parts = []
    beta = f"root({show_poly(value.minpoly)}, {value.index_b})"
    for j, coeff in enumerate(value.coeffs):
        text = show_field_at(coeff, value.minpoly, value.index_a)
        if text == "0":
            continue
        if j == 0:
            parts.append(text)
        elif j == 1:
            if text == "1":
                parts.append(beta)
            elif text == "-1":
                parts.append("-" + beta)
            else:
                parts.append(f"({text}) * {beta}")
        else:
            if text == "1":
                parts.append(f"{beta}^{j}")
            elif text == "-1":
                parts.append(f"-{beta}^{j}")
            else:
                parts.append(f"({text}) * {beta}^{j}")
    if not parts:
        return "0"
    out = parts[0]
    for part in parts[1:]:
        if part.startswith("-"):
            out += " - " + part[1:]
        else:
            out += " + " + part
    return out
