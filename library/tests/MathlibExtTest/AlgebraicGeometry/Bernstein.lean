/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Bernstein.CardZeros

/-!
# Tests for Bernstein's theorem in the plane

Checks for Newton polygons and mixed areas of points and segments, single-term sparse Laurent
polynomials, and the count of common zeros for two constant polynomials.
-/

noncomputable section

@[expose]
public section

namespace BernsteinTest

open MathlibExt.AlgebraicGeometry.BernsteinWanted MathlibExt.AlgebraicGeometry.Bernstein

/-- The Newton polygon of a single exponent is a point. -/
example (v : Fin 2 → ℤ) : newtonPolygon {v} = {fun i ↦ (v i : ℝ)} :=
  newtonPolygon_singleton v

/-- A point has mixed area zero with every Newton polygon. -/
example (A : Finset (Fin 2 → ℤ)) (hA : A.Nonempty) (v : Fin 2 → ℤ) :
    mixedArea A {v} hA (Finset.singleton_nonempty v) = 0 :=
  mixedArea_singleton_right A hA v

/-- The mixed area is symmetric. -/
example (A B : Finset (Fin 2 → ℤ)) (hA : A.Nonempty) (hB : B.Nonempty) :
    mixedArea A B hA hB = mixedArea B A hB hA :=
  mixedArea_comm A B hA hB

/-- Two parallel segments have mixed area zero. -/
example : mixedArea {![0, 0], ![1, 0]} {![0, 0], ![2, 0]} (by simp) (by simp) = 0 := by
  apply mixedArea_of_degenerate
  intro u hu u' hu' v hv v' hv'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hu' hv hv'
  rcases hu with rfl | rfl <;> rcases hu' with rfl | rfl <;> rcases hv with rfl | rfl <;>
    rcases hv' with rfl | rfl <;> simp

/-- A single-term sparse Laurent polynomial is a monomial. -/
example (u : Fin 2 → ℤ) (a : ({u} : Finset (Fin 2 → ℤ)) → ℂ) (z : ℂˣ × ℂˣ) :
    sparseEval {u} a z =
      a ⟨u, Finset.mem_singleton_self u⟩ * ((z.1 ^ u 0 * z.2 ^ u 1 : ℂˣ) : ℂ) :=
  sparseEval_singleton u a z

/-- Two generic constant polynomials have no common zero in the torus. -/
example : ∃ D : MvPolynomial (({0} : Finset (Fin 2 → ℤ)) ⊕ ({0} : Finset (Fin 2 → ℤ))) ℂ,
    D ≠ 0 ∧ ∀ a b, MvPolynomial.eval (Sum.elim a b) D ≠ 0 →
      {z : ℂˣ × ℂˣ | sparseEval {0} a z = 0 ∧ sparseEval {0} b z = 0} = ∅ := by
  obtain ⟨D, hD, h⟩ := card_zeros_eq_mixedArea {0} {0} (Finset.singleton_nonempty 0)
    (Finset.singleton_nonempty 0)
  refine ⟨D, hD, fun a b hab ↦ ?_⟩
  obtain ⟨hfin, h2⟩ := h a b hab
  rw [mixedArea_singleton_right] at h2
  exact (Set.ncard_eq_zero hfin).mp (by exact_mod_cast h2)

end BernsteinTest
