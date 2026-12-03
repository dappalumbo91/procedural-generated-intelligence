"""Where a named chart or metric is defined: the nonzero conditions a geometric result carries.

A metric component such as r / (r - 2 m), the inverse metric, and every Christoffel symbol,
curvature tensor, Hodge star or Killing field computed from it divide by the metric's
denominators and by det g. The exact rational-function and elementary-function arithmetic
cancels those divisors, so a reduced result such as kretschmann(metric(schwarzschild)) =
48 m^2 / r^6 no longer shows the horizon factor r - 2 m it was computed through. The result
holds only on the chart, so it carries the chart's conditions, in the same `given … ≠ 0`
form as the rational-function results. Off the chart the case stays open.

Each entry below is read off the metric as it is built in pgi.math.metric:
- schwarzschild: g_tt = -(1 - 2m/r), g_rr = 1/(1 - 2m/r), det g = -r^4 sin(theta)^2.
- kerr (Boyer-Lindquist): g has rho^2 = r^2 + a^2 cos(theta)^2 and Delta = r^2 - 2 m r + a^2
  in its denominators, and det g = -rho^4 sin(theta)^2.
- flrw cartesian: det g = -a(t)^6.
- flrw closed: g_rr = a(t)^2 / (1 - r^2), det g = -a(t)^6 r^4 sin(theta)^2 / (1 - r^2).
- flrw open: g_rr = a(t)^2 / (1 + r^2), which never vanishes over the reals, and
  det g = -a(t)^6 r^4 sin(theta)^2 / (1 + r^2).
- s2 angular: det g = sin(theta)^2. The stereographic charts, e2, e3 and Minkowski have
  denominators and determinants that never vanish over the reals, so they add nothing.
A chart transition divides by the coordinate that the other chart cannot reach.
"""

from __future__ import annotations

import re

from pgi.math.syntax import App, Term, Var

_METRIC_ALIASES = {
    "schw": "schwarzschild",
    "friedmann": "flrw",
    "sphere": "s2",
}

_CHART_ALIASES = {
    "flrw": {"closed": "closed", "k1": "closed", "spherical": "closed", "open": "open", "km1": "open", "hyperbolic": "open"},
    "s2": {"angular": "angular", "thetaphi": "angular"},
}

_METRIC_DOMAINS: dict[tuple[str, str], tuple[str, ...]] = {
    ("schwarzschild", ""): ("r ≠ 0", "r - 2 * m ≠ 0", "sin(theta) ≠ 0"),
    ("kerr", ""): ("r^2 + a^2 * cos(theta)^2 ≠ 0", "r^2 - 2 * m * r + a^2 ≠ 0", "sin(theta) ≠ 0"),
    ("flrw", ""): ("a(t) ≠ 0",),
    ("flrw", "closed"): ("a(t) ≠ 0", "r ≠ 0", "1 - r^2 ≠ 0", "sin(theta) ≠ 0"),
    ("flrw", "open"): ("a(t) ≠ 0", "r ≠ 0", "sin(theta) ≠ 0"),
    ("s2", "angular"): ("sin(theta) ≠ 0",),
}

_TRANSITION_DOMAINS: dict[tuple[str, str, str], tuple[str, ...]] = {
    ("s1", "north", "south"): ("u ≠ 0",),
    ("s1", "south", "north"): ("v ≠ 0",),
    ("s2", "north", "south"): ("u^2 + v^2 ≠ 0",),
    ("s2", "south", "north"): ("p^2 + q^2 ≠ 0",),
    ("rp1", "u0", "u1"): ("t ≠ 0",),
    ("rp1", "u1", "u0"): ("s ≠ 0",),
}


def _reverse_transitions(outer: Term, inner: Term) -> bool:
    """compose(transition(M, a, b), transition(M, b, a)): the outer map starts on the inner map's chart."""
    if not all(isinstance(t, App) and t.op == "transition" and len(t.args) == 3 for t in (outer, inner)):
        return False
    o = [_name(arg) for arg in outer.args]
    i = [_name(arg) for arg in inner.args]
    if not all(o) or not all(i):
        return False
    return _METRIC_ALIASES.get(o[0], o[0]) == _METRIC_ALIASES.get(i[0], i[0]) and o[1] == i[2]


def _name(term: Term) -> str | None:
    return term.name if isinstance(term, Var) else None


def _metric_key(manifold: str, chart: str | None) -> tuple[str, str] | None:
    manifold = _METRIC_ALIASES.get(manifold, manifold)
    chart_key = _CHART_ALIASES.get(manifold, {}).get(chart or "", "")
    key = (manifold, chart_key)
    return key if key in _METRIC_DOMAINS else None


def chart_conditions(*terms: Term) -> tuple[str, ...]:
    """The nonzero conditions of every named metric or chart transition the terms use."""
    found: list[str] = []

    def add(items: tuple[str, ...]) -> None:
        for item in items:
            if item not in found:
                found.append(item)

    def walk(term: Term) -> None:
        if not isinstance(term, App):
            return
        args = term.args
        names = [_name(arg) for arg in args]
        if term.op == "transition" and len(args) == 3 and all(names):
            manifold = _METRIC_ALIASES.get(names[0], names[0])
            add(_TRANSITION_DOMAINS.get((manifold, names[1], names[2]), ()))
        for index, name in enumerate(names):
            if name is None:
                continue
            chart = names[index + 1] if index + 1 < len(names) else None
            key = _metric_key(name, chart)
            if key is not None:
                add(_METRIC_DOMAINS[key])
        if term.op == "compose" and len(args) == 2 and _reverse_transitions(args[0], args[1]):
            # A transition maps the chart overlap onto the overlap, so the outer transition's
            # condition already holds on the inner one's image; only the inner condition is needed.
            walk(args[1])
            return
        for arg in args:
            walk(arg)

    for term in terms:
        walk(term)
    return tuple(found)


def geometric_conditions(*terms: Term) -> tuple[str, ...]:
    """Chart conditions, then every explicit non-constant divisor in the terms themselves."""
    from pgi.math.poly import nonzero_conditions

    out = list(chart_conditions(*terms))
    for item in nonzero_conditions(*terms):
        if item not in out:
            out.append(item)
    return simplify_conditions(tuple(out))


def _power_base(item: str) -> str | None:
    """The base X of a condition `X^n ≠ 0` or `(X)^n ≠ 0` with n >= 1, else None."""
    match = re.fullmatch(r"(?:\((.+)\)|([A-Za-z_][A-Za-z_0-9]*(?:\([^()]*\))?))\^([1-9][0-9]*) ≠ 0", item)
    if not match:
        return None
    base = match.group(1) or match.group(2)
    depth = 0
    for char in base:
        depth += {"(": 1, ")": -1}.get(char, 0)
        if depth < 0:
            return None  # (x + 1) * (x - 1)^2: the parentheses are not one base
    return base if depth == 0 else None


def simplify_conditions(conditions: tuple[str, ...]) -> tuple[str, ...]:
    """X^n ≠ 0 holds exactly when X ≠ 0, so the power is dropped when X ≠ 0 is listed, and is written as X ≠ 0 otherwise."""
    out: list[str] = []
    for item in conditions:
        base = _power_base(item)
        plain = f"{base} ≠ 0" if base is not None else item
        if plain not in out:
            out.append(plain)
    return tuple(out)
