from __future__ import annotations

from pgi.math.kernel import KernelError
from pgi.math.numerals import add_lines, sub_lines
from pgi.math.prove import _note, rules_from_ask
from pgi.model import Request, Rule

__all__ = ["BasePack", "add_lines", "sub_lines"]


class BasePack:
    """Integer kernel. Every numeric claim is a checked theorem."""

    name = "base"

    def active(self, request: Request) -> bool:
        return True

    def exclusions(self) -> tuple[tuple[str, str], ...]:
        return ()

    def rules(self, request: Request) -> tuple[Rule, ...]:
        try:
            return rules_from_ask(request.ask, request.facts)
        except RecursionError:
            # A term too deep to walk is left open rather than crashing the unfold.
            return (_note("this expression nests too deeply to check, so it stays open"),)
        except KernelError as error:
            # The kernel refused a step (a wrong arity, a free variable where a numeral is needed).
            # Nothing is proved, so the ask stays open instead of crashing the unfold.
            return (_note(f"the kernel refused this input ({error}), so it stays open"),)
