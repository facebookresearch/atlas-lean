/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.ObservedOrder

open Filter Set Topology
open MathlibExt.Analysis.Numerical

-- The differences are 1 and 2, so their log ratio is the same as the log of the refinement.
example : observedOrder 2 1 2 4 = some 1 := by
  apply observedOrder_eq_some_iff.mpr
  rw [threeGridRatio_eq, show ((4 : ℝ) - 2) / (2 - 1) = 2 by norm_num]
  refine ⟨by norm_num, ?_⟩
  rw [div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']

-- Non-dyadic refinement: the ratio of differences is 3, so the denominator must be log 3.
example : observedOrder 3 2 6 18 = some 1 := by
  apply observedOrder_eq_some_iff.mpr
  rw [threeGridRatio_eq, show ((18 : ℝ) - 6) / (6 - 2) = 3 by norm_num]
  refine ⟨by norm_num, ?_⟩
  rw [div_self (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne']

-- Both differences may be negative. They have the same sign, and the order is still positive.
example : observedOrder 2 (-1) (-2) (-4) = some 1 := by
  apply observedOrder_eq_some_iff.mpr
  rw [threeGridRatio_eq, show ((-4 : ℝ) - (-2)) / (-2 - (-1)) = 2 by norm_num]
  refine ⟨by norm_num, ?_⟩
  rw [div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']

-- A smaller next difference gives ratio 1/2, not 2, and order −1 at refinement ratio 2.
example : observedOrder 2 1 2 (5 / 2) = some (-1) := by
  apply observedOrder_eq_some_iff.mpr
  rw [threeGridRatio_eq, show ((5 / 2 : ℝ) - 2) / (2 - 1) = (2 : ℝ)⁻¹ by norm_num,
    Real.log_inv]
  refine ⟨by norm_num, ?_⟩
  rw [neg_div, div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']

example : observedOrder 2 1 2 3 = some 0 := by
  apply observedOrder_eq_some_iff.mpr
  rw [threeGridRatio_eq, show ((3 : ℝ) - 2) / (2 - 1) = 1 by norm_num, Real.log_one, zero_div]
  norm_num

-- The sign guard rejects oscillation and a zero ratio, even though `Real.log` is total.
example : observedOrder 2 1 2 1 = none := by
  rw [observedOrder_eq_none_iff, threeGridRatio_eq]
  norm_num

example : observedOrder 2 1 2 2 = none := by
  rw [observedOrder_eq_none_iff, threeGridRatio_eq]
  norm_num

-- A vanishing denominator and a non-refinement are separate invalid inputs.
example : observedOrder 2 1 1 4 = none := by
  rw [observedOrder_eq_none_iff, threeGridRatio_eq]
  norm_num

example : observedOrder 1 1 2 4 = none := by
  rw [observedOrder_eq_none_iff, threeGridRatio_eq]
  norm_num

-- Independently, adding a cubic that vanishes at all three spacings changes the limit.
example : ∃ G : ℝ → ℝ, G 1 = 1 ∧ G 2 = 2 ∧ G 4 = 4 ∧
    Tendsto G (nhdsWithin 0 (Ioi 0)) (𝓝 7) := by
  let G : ℝ → ℝ := fun x ↦ x - (7 / 8) * (x - 1) * (x - 2) * (x - 4)
  refine ⟨G, by norm_num [G], by norm_num [G], by norm_num [G], ?_⟩
  have hG : Continuous G := by
    unfold G
    fun_prop
  have h : Tendsto G (𝓝 (0 : ℝ)) (𝓝 (G 0)) := hG.continuousAt
  have hz : G 0 = 7 := by norm_num [G]
  rw [hz] at h
  exact h.mono_left nhdsWithin_le_nhds

-- Client of the general theorem: identical observations allow two distinct right limits.
example : ∃ F G : ℝ → ℝ,
    F 1 = 1 ∧ F 2 = 2 ∧ F 4 = 4 ∧ G 1 = 1 ∧ G 2 = 2 ∧ G 4 = 4 ∧
    Tendsto F (nhdsWithin 0 (Ioi 0)) (𝓝 0) ∧
    Tendsto G (nhdsWithin 0 (Ioi 0)) (𝓝 7) := by
  have h₀ (L : ℝ) := exists_tendsto_of_three_samples
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (2 : ℝ) < 4) 1 2 4 L
  obtain ⟨F, hF₁, hF₂, hF₄, hFlim⟩ := h₀ 0
  obtain ⟨G, hG₁, hG₂, hG₄, hGlim⟩ := h₀ 7
  exact ⟨F, G, hF₁, hF₂, hF₄, hG₁, hG₂, hG₄, hFlim, hGlim⟩
