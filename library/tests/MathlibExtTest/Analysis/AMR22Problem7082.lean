/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.AMR22Problem7082
import Mathlib.Analysis.Analytic.Constructions

/-! # A two-point holomorphic motion -/

namespace MathlibExtTest.Analysis.AMR22Problem7082

open MathlibExt.Analysis.AMR22Problem7082Wanted

private theorem dilation_motion : IsInjectiveInParam ({0, 1} : Set ℂ) (fun w z => (1 + z) * w) ∧
    IsAnalyticInDisc ({0, 1} : Set ℂ) (fun w z => (1 + z) * w) ∧
    IsNormalizedAtZero ({0, 1} : Set ℂ) (fun w z => (1 + z) * w) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz a _ b _ hab
    have hzNorm : ‖z‖ < 1 := by
      simpa [UnitDisc, Metric.mem_ball, dist_zero_right] using hz
    have hzNe : 1 + z ≠ 0 := by
      intro h
      have hzEq : z = -1 := eq_neg_of_add_eq_zero_right h
      simp [hzEq] at hzNorm
    exact mul_left_cancel₀ hzNe hab
  · intro w _
    exact ((analyticOn_const.add analyticOn_id).mul analyticOn_const)
  · intro w _
    simp

/-- There is an analytic path through 2 that avoids both moving points. -/
example : ∃ g : ℂ → ℂ, AnalyticOn ℂ g UnitDisc ∧ g 0 = 2 ∧
    ∀ z ∈ UnitDisc, g z ≠ 0 ∧ g z ≠ 1 + z := by
  obtain ⟨hi, hd, hn⟩ := dilation_motion
  obtain ⟨G, hG, hA, hN, hE⟩ := conjecture_holds _ _ hi hd hn
  refine ⟨G 2, hA 2 trivial, hN 2 trivial, fun z hz => ?_⟩
  have h₀ : G 0 z = 0 := by simpa using hE 0 (by simp) z hz
  have h₁ : G 1 z = 1 + z := by simpa using hE 1 (by simp) z hz
  exact ⟨fun h => (by norm_num : (2 : ℂ) ≠ 0)
    (hG z hz (Set.mem_univ _) (Set.mem_univ _) (h.trans h₀.symm)),
    fun h => (by norm_num : (2 : ℂ) ≠ 1)
      (hG z hz (Set.mem_univ _) (Set.mem_univ _) (h.trans h₁.symm))⟩

end MathlibExtTest.Analysis.AMR22Problem7082
