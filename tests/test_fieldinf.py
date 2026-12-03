"""Discharged citations (wide-width rate, Gaussian translation) and the free field on infinitely many modes."""

from __future__ import annotations

import unittest

from pgi.engine import unfold
from pgi.math import discharge, fockinf
from pgi.math.continuum import _q
from pgi.math.induct import uniform_theorem
from pgi.model import Request


def run(ask: str) -> str:
    return unfold(Request(ask=ask, seed=1), use_store=False).claims[0].atom


class DischargeTests(unittest.TestCase):
    def test_theorems_check(self) -> None:
        for name in (*discharge.THEOREMS, *fockinf.THEOREMS):
            self.assertTrue(uniform_theorem(name).checks, name)

    def test_wide_width_certificates(self) -> None:
        self.assertEqual(run("what is widecert(5/2, 0, 1/10)"), "certified(2)")
        self.assertEqual(run("what is widecert(1, 3, 1/10)"), "certified(1)")
        self.assertEqual(run("what is widecert(0, 0, 1/10)"), "open(a positive width and tolerance are needed)")

    def test_cited_list_no_longer_names_translation_or_closedness(self) -> None:
        shown = run("what is uniform(step_density)")
        self.assertNotIn("translation invariance", shown)
        self.assertNotIn("closedness", shown)
        for gone in ("Minkowski", "Tonelli", "Fubini", "standing value"):
            self.assertNotIn(gone, shown)
        self.assertEqual(shown, "forall(the Hermite span is dense in L2_step, the completion of the rational step functions)")


class InfiniteModeFockTests(unittest.TestCase):
    def test_ccr_on_far_modes(self) -> None:
        v = fockinf.create(10**6, fockinf.create(2, fockinf.vacuum()))
        for k, j in ((10**6, 10**6), (10**6, 7), (2, 2)):
            lhs = fockinf.vec_sub(fockinf.annihilate(k, fockinf.create(j, v)), fockinf.create(j, fockinf.annihilate(k, v)))
            self.assertEqual(lhs, v if k == j else {})

    def test_norms_and_energy(self) -> None:
        v = fockinf.create(5, fockinf.create(5, fockinf.create(9, fockinf.vacuum())))
        self.assertEqual(fockinf.inner(v, v), _q(2))
        self.assertEqual(fockinf.energy_terms(v), {((5, 2), (9, 1)): {5: 2, 9: 1}})

    def test_omega_enclosure(self) -> None:
        self.assertTrue(run("what is omegaenclose(3, 4, 40)").startswith("interval("))
        self.assertEqual(run("what is omegaenclose(1, -1, 4)"), "open(a mass must be a nonnegative rational)")
        self.assertIn("given the box only (Fourier completeness checked in pgi.math.boxfourier)", run("what is uniform(free_hamiltonian)"))


if __name__ == "__main__":
    unittest.main()
