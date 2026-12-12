/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Normed.Module.Convex
import MathlibExt.Analysis.Convex.SubgradientAtMinimizer

/-! Tests for the subgradient condition at a constrained minimizer. -/

-- The absolute value has a kink at the minimizer. The global inequality at 1, which is
-- outside the constraint, forces a nonzero normal residual.
private theorem abs_has_subgradient_with_nonzero_normal : ∃ g : ℝ →L[ℝ] ℝ,
    (∀ v : ℝ, g v ≤ |v|) ∧ (∀ v ≤ 0, 2 * v - g v ≤ 0) ∧ 1 ≤ 2 - g 1 := by
  let p : ℝ →L[ℝ] ℝ := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  have hp (v : ℝ) : p v = 2 * v := rfl
  have hconv : ConvexOn ℝ Set.univ (fun v : ℝ ↦ |v|) := by
    rw [show (fun v : ℝ ↦ |v|) = norm from funext fun v ↦ (Real.norm_eq_abs v).symm]
    exact convexOn_univ_norm
  have hmin : IsMinOn (fun v : ℝ ↦ |v| - p v) (Set.Iic 0) 0 := by
    intro v hv
    have hvle : v ≤ 0 := hv
    change |(0 : ℝ)| - p 0 ≤ |v| - p v
    simp only [hp, abs_zero, mul_zero, sub_zero]
    linarith [abs_nonneg v]
  obtain ⟨g, hglobal, hnormal⟩ := hconv.exists_subgradient_of_isMinOn_sub continuous_abs
    (convex_Iic 0) p (show (0 : ℝ) ∈ Set.Iic 0 from le_rfl) hmin
  have hglobal' (v : ℝ) : g v ≤ |v| := by simpa using hglobal v
  refine ⟨g, hglobal', ?_, ?_⟩
  · intro v hv
    simpa only [sub_zero, sub_apply, hp] using hnormal v hv
  · linarith [show g (1 : ℝ) ≤ 1 by simpa using hglobal' 1]

-- On the nonconvex set {-1, 1}, both points minimize the square. At -1 the global
-- subgradient inequality at 0 conflicts with the feasible-direction inequality at 1.
private theorem sq_has_no_subgradient_with_normal_on_pair :
    let s : Set ℝ := {-1, 1}
    let f : ℝ → ℝ := fun v ↦ v ^ 2
    ConvexOn ℝ Set.univ f ∧ Continuous f ∧ (-1 : ℝ) ∈ s ∧ IsMinOn f s (-1) ∧
    ¬ ∃ g : ℝ →L[ℝ] ℝ, (∀ v, f (-1) + g (v - (-1)) ≤ f v) ∧
      ∀ v ∈ s, ((0 : ℝ →L[ℝ] ℝ) - g) (v - (-1)) ≤ 0 := by
  dsimp only
  refine ⟨?_, continuous_id.pow 2, by simp, ?_, ?_⟩
  · exact Even.convexOn_pow (by norm_num : Even (2 : ℕ))
  · intro v hv
    change (-1 : ℝ) ^ 2 ≤ v ^ 2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl <;> norm_num
  · rintro ⟨g, hglobal, hnormal⟩
    have h₀ := hglobal 0
    have h₁ := hnormal 1 (by simp)
    norm_num [sub_apply] at h₀ h₁
    have h₂ : g (2 : ℝ) = g 1 + g 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, map_add]
    linarith
