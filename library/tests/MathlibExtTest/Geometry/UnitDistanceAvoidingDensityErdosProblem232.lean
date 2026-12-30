/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.UnitDistanceAvoidingDensityErdosProblem232

/-!
# Tests for the density bound of planar sets avoiding unit distances

The bound is applied to the union of the open discs of radius `1 / 2` about the points of `2 ℤ²`, a
periodic set of positive density without unit distances. A corollary finds two points at distance
`1` in each measurable set whose upper density exceeds `1 / 4`.
-/

namespace MathlibExtTest.Geometry.UnitDistanceAvoidingDensityErdosProblem232

open MeasureTheory
open MathlibExt.Geometry.UnitDistanceAvoidingDensityErdosProblem232Wanted

/-- The point `(2 m, 2 n)`. -/
private noncomputable def center (p : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[2 * (p.1 : ℝ), 2 * (p.2 : ℝ)]

/-- The open discs of radius `1 / 2` about the points of `2 ℤ²`. -/
private noncomputable def discs : Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋃ p : ℤ × ℤ, Metric.ball (center p) (1 / 2)

private theorem two_le_dist {p q : ℤ × ℤ} (h : p ≠ q) : 2 ≤ dist (center p) (center q) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  refine Real.le_sqrt_of_sq_le ?_
  have key : (1 : ℤ) ≤ (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 := by
    by_contra hlt
    have h₁ : p.1 - q.1 = 0 := by nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
    have h₂ : p.2 - q.2 = 0 := by nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
    exact h (Prod.ext (sub_eq_zero.1 h₁) (sub_eq_zero.1 h₂))
  have key' : (1 : ℝ) ≤ ((p.1 : ℝ) - q.1) ^ 2 + ((p.2 : ℝ) - q.2) ^ 2 := by exact_mod_cast key
  simp only [center, Real.dist_eq, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith

private theorem discs_avoid : ∀ x ∈ discs, ∀ y ∈ discs, dist x y ≠ 1 := by
  intro x hx y hy hxy
  obtain ⟨p, hp⟩ := Set.mem_iUnion.1 hx
  obtain ⟨q, hq⟩ := Set.mem_iUnion.1 hy
  rw [Metric.mem_ball] at hp hq
  by_cases hpq : p = q
  · subst hpq
    linarith [dist_triangle_right x y (center p)]
  · linarith [two_le_dist hpq, dist_triangle4 (center p) x y (center q), dist_comm (center p) x]

/-- The bound for the discs of radius `1 / 2` about the points of `2 ℤ²`. -/
example : Filter.limsup (fun R : ℝ => volume (discs ∩ Metric.ball 0 R) /
    volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R)) Filter.atTop ≤ 1 / 4 :=
  unitDistanceAvoidingDensityAtMostQuarter_holds discs
    (MeasurableSet.iUnion fun _ => measurableSet_ball) discs_avoid

/-- A measurable set of upper density more than `1 / 4` has two points at distance `1`. -/
example {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : MeasurableSet A)
    (h : 1 / 4 < Filter.limsup (fun R : ℝ => volume (A ∩ Metric.ball 0 R) /
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R)) Filter.atTop) :
    ∃ x ∈ A, ∃ y ∈ A, dist x y = 1 := by
  by_contra! hne
  exact not_lt.2 (unitDistanceAvoidingDensityAtMostQuarter_holds A hA hne) h

end MathlibExtTest.Geometry.UnitDistanceAvoidingDensityErdosProblem232
