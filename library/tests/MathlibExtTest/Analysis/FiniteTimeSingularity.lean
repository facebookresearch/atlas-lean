/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.FiniteTimeSingularity

/-!
# Tests for the finite-time singularity of the incompressible Euler equations

Corollaries of
`MathlibExt.Analysis.FiniteTimeSingularityWanted.FiniteTimeSingularity.theorem_1`: the integral in
the blow-up criterion exceeds every bound before time `1`, the supremum of the vorticity is
unbounded on `[0, 1)`, and the origin is a stagnation point of the solution at every time.
-/

namespace MathlibExtTest.Analysis.FiniteTimeSingularity

open MathlibExt.Analysis.FiniteTimeSingularityWanted
open MathlibExt.Analysis.FiniteTimeSingularityWanted.FiniteTimeSingularity
open Set Filter Topology

/-- The Beale--Kato--Majda integral exceeds every given bound strictly before time `1`, for a
solution that starts from data in `C^{1,α}`. -/
example : ∃ α > 0, ∃ u₀, IsContDiffHolder ℝ α u₀ ∧ ∃ p u, IsLocalEulerEquationSolution p u₀ 1 u ∧
    ∀ M : ℝ, ∃ t ∈ Ioo (0 : ℝ) 1, M < ∫ s in 0..t, ⨆ x, ‖vorticity (u · s) x‖ := by
  obtain ⟨α, hα, u₀, -, -, hu₀, -, p, u, -, hu, -, hlim⟩ := theorem_1
  refine ⟨α, hα, u₀, hu₀, p, u, hu, fun M ↦ ?_⟩
  obtain ⟨t, h1, h2⟩ := ((hlim.eventually_gt_atTop M).and
    (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num))).exists
  exact ⟨t, h2, h1⟩

/-- No constant bounds the supremum of the vorticity on `[0, 1)`, although the solution is in
`C^{1,α}` up to every earlier time. -/
example : ∃ α > 0, ∃ u₀ p u, IsLocalEulerEquationSolution p u₀ 1 u ∧
    (∀ T ∈ Ioo 0 1, IsContDiffHolderOn ℝ α u.uncurry (univ ×ˢ Icc 0 T)) ∧
    ∀ M : ℝ, ∃ s ∈ Ico (0 : ℝ) 1, M < ⨆ x, ‖vorticity (u · s) x‖ := by
  obtain ⟨α, hα, u₀, -, -, -, -, p, u, -, hu, hreg, hlim⟩ := theorem_1
  refine ⟨α, hα, u₀, p, u, hu, hreg, fun M ↦ ?_⟩
  by_contra! h
  obtain ⟨t, h1, h2⟩ := ((hlim.eventually_gt_atTop |M|).and
    (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num))).exists
  have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := |M|)
    (f := fun s ↦ ⨆ x, ‖vorticity (u · s) x‖) fun s hs ↦ by
      rw [uIoc_of_le h2.1.le] at hs
      rw [Real.norm_of_nonneg (Real.iSup_nonneg fun x ↦ norm_nonneg _)]
      exact (h s ⟨hs.1.le, hs.2.trans_lt h2.2⟩).trans (le_abs_self M)
  rw [sub_zero, abs_of_pos h2.1] at h3
  have h4 : |M| * t ≤ |M| := mul_le_of_le_one_right (abs_nonneg M) h2.2.le
  exact absurd h1 (not_lt.2 ((le_abs_self _).trans (h3.trans h4)))

/-- The odd symmetry forces the origin to be a stagnation point at every time before the
singularity. -/
example : ∃ p u₀ u, IsLocalEulerEquationSolution p u₀ 1 u ∧ ∀ t ∈ Ico (0 : ℝ) 1, u 0 t = 0 := by
  obtain ⟨-, -, u₀, -, -, -, -, p, u, hodd, hu, -, -⟩ := theorem_1
  refine ⟨p, u₀, u, hu, fun t ht ↦ ?_⟩
  obtain ⟨h0, h1, h2⟩ := hodd t ht
  have e0 := (h0 0 0).1 0
  have e1 := (h1 0 0).2.1 0
  have e2 := (h2 0 0).2.2 0
  have hz : (!₂[0, 0, 0] : EuclideanSpace ℝ (Fin 3)) = 0 := by ext i; fin_cases i <;> rfl
  simp only [neg_zero, hz] at e0 e1 e2
  ext i
  fin_cases i
  · exact self_eq_neg.1 e0
  · exact self_eq_neg.1 e1
  · exact self_eq_neg.1 e2

end MathlibExtTest.Analysis.FiniteTimeSingularity
