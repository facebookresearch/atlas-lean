/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Convex.AffineSlaterDuality
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for refined Slater duality

Two tight affine inequalities fix the first coordinate, two redundant equalities fix the second,
and an absolute-value inequality bounds the third. The fourth coordinate is free.
-/

namespace MathlibExtTest.Analysis.Convex.AffineSlaterDuality

open Set MathlibExt.Analysis.Convex.LagrangeDuality

private abbrev E := Fin 4 → ℝ

private def coord (i : Fin 4) : E →ₗ[ℝ] ℝ := LinearMap.proj i

private def A : E →ₗ[ℝ] (Fin 2 → ℝ) := LinearMap.pi fun _ ↦ coord 1

private def b : Fin 2 → ℝ := fun _ ↦ 3

private def a (x : E) : Fin 2 → ℝ := A x - b

private def affine : Set (Fin 3) := {0, 1}

private noncomputable def f : Fin 3 → E → ℝ :=
  ![fun x ↦ x 0, fun x ↦ -x 0, fun x ↦ |x 2| - 1]

private noncomputable def point (t u : ℝ) : E := ![0, 3, t, u]

private theorem f_convex (i : Fin 3) : ConvexOn ℝ univ (f i) := by
  fin_cases i
  · exact (coord 0).convexOn convex_univ
  · exact (-(coord 0)).convexOn convex_univ
  · have h := ((convexOn_univ_norm (E := ℝ)).comp_linearMap (coord 2)).add_const (-1)
    change ConvexOn ℝ univ (fun x : E ↦ ‖x 2‖ + (-1 : ℝ)) at h
    simpa [f, Real.norm_eq_abs, sub_eq_add_neg] using h

private theorem f_affine (i : Fin 3) (hi : i ∈ affine) :
    ∃ g : E →ᵃ[ℝ] ℝ, EqOn (f i) g univ := by
  fin_cases i
  · exact ⟨(coord 0).toAffineMap, fun _ _ ↦ rfl⟩
  · exact ⟨(-(coord 0)).toAffineMap, fun _ _ ↦ rfl⟩
  · simp [affine] at hi

private theorem point_eq (t u : ℝ) : A (point t u) = b := by
  ext j
  simp [A, coord, point, b]

private theorem slater_point :
    ∃ x ∈ intrinsicInterior ℝ (univ : Set E), A x = b ∧
      (∀ i ∈ affine, f i x ≤ 0) ∧ (∀ i ∉ affine, f i x < 0) := by
  refine ⟨point 0 0, interior_subset_intrinsicInterior (by simp), point_eq 0 0, ?_, ?_⟩
  · intro i hi
    fin_cases i
    all_goals norm_num [affine] at hi
    all_goals norm_num [f, point]
  · intro i hi
    fin_cases i
    all_goals norm_num [affine] at hi
    norm_num [f, point]

private theorem point_feasible {t : ℝ} (ht : |t| ≤ 1) (u : ℝ) :
    point t u ∈ {x ∈ {x ∈ univ | a x = 0} | ∀ i, f i x ≤ 0} := by
  refine ⟨⟨mem_univ _, sub_eq_zero.mpr (point_eq t u)⟩, fun i ↦ ?_⟩
  fin_cases i <;> simp [f, point, ht]

private def boundedObjective : E →ₗ[ℝ] ℝ := -coord 0 + coord 1 - coord 2

-- The optimum is attained at the endpoint of the absolute-value constraint.
example : mixedDualValue univ boundedObjective f a = ((2 : ℝ) : EReal) ∧
    ∃ μ ν, 0 ≤ μ ∧ mixedDualFunction univ boundedObjective f a μ ν = ((2 : ℝ) : EReal) := by
  have hval : primalValue {x ∈ univ | a x = 0} boundedObjective f = ((2 : ℝ) : EReal) := by
    refine le_antisymm ?_ (le_iInf₂ fun x hx ↦ EReal.coe_le_coe_iff.mpr ?_)
    · have h : primalValue {x ∈ univ | a x = 0} boundedObjective f ≤
          (boundedObjective (point 1 0) : EReal) :=
        iInf₂_le (point 1 0) (point_feasible (by norm_num) 0)
      have hp : boundedObjective (point 1 0) = 2 := by
        norm_num [boundedObjective, coord, point]
      rwa [hp] at h
    · have h₀ := hx.2 0
      have h₀' := hx.2 1
      have h₂ := hx.2 2
      have h₁ := congrFun (sub_eq_zero.mp hx.1.2 : A x = b) (0 : Fin 2)
      change x 0 ≤ 0 at h₀
      change -x 0 ≤ 0 at h₀'
      change |x 2| - 1 ≤ 0 at h₂
      change x 1 = 3 at h₁
      change 2 ≤ -x 0 + x 1 - x 2
      linarith [le_abs_self (x 2)]
  have h := mixedDualValue_eq_and_attained_of_slater A b affine
    (boundedObjective.convexOn convex_univ) f_convex f_affine slater_point
  change mixedDualValue univ boundedObjective f a = _ ∧ _ at h
  have heq : mixedDualValue univ boundedObjective f a = ((2 : ℝ) : EReal) := h.1.trans hval
  obtain ⟨μ, ν, hμ, hν⟩ := h.2 (heq.symm ▸ EReal.bot_lt_coe 2)
  exact ⟨heq, μ, ν, hμ, hν.trans heq⟩

-- The free fourth coordinate makes the primal unbounded below.
example : mixedDualValue univ (⇑(-coord 3)) f a = ⊥ := by
  let v := primalValue {x ∈ univ | a x = 0} (⇑(-coord 3)) f
  have hv : v = ⊥ := by
    refine le_bot_iff.mp (le_of_not_gt fun h ↦ ?_)
    obtain ⟨r, _, hr⟩ := EReal.exists_between_coe_real h
    have hle : v ≤ ((r : ℝ) : EReal) := by
      have hpt : v ≤ ((-coord 3) (point 0 (-r)) : EReal) :=
        iInf₂_le (point 0 (-r)) (point_feasible (by norm_num) (-r))
      simpa [coord, point] using hpt
    exact (not_lt_of_ge hle) hr
  exact (mixedDualValue_eq_and_attained_of_slater A b affine
    ((-coord 3).convexOn convex_univ) f_convex f_affine slater_point).1.trans hv

end MathlibExtTest.Analysis.Convex.AffineSlaterDuality
