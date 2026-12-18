/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Series.TanneryFiniteSums
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Tests for Tannery's theorem for sums of growing length

* `∑_{k<N} 2⁻ᵏ N / (N + 1) → ∑' k, 2⁻ᵏ = 2`: each term tends to `2⁻ᵏ` and is at most `2⁻ᵏ`;
  once from the summable bound `2⁻ᵏ`, once from the geometric bound `1 · (1/2)ᵏ`.
-/

namespace MathlibExtTest.Analysis.Series.TanneryFiniteSums

open Finset Filter Topology MathlibExt.Analysis.Series

example : Tendsto (fun N : ℕ => ∑ k ∈ range N, ((1 : ℝ) / 2) ^ k * (N / (N + 1))) atTop
    (𝓝 2) := by
  have h : Tendsto (fun N : ℕ => ∑ k ∈ range N, ((1 : ℝ) / 2) ^ k * (N / (N + 1))) atTop
      (𝓝 (∑' k : ℕ, ((1 : ℝ) / 2) ^ k)) := by
    refine tendsto_sum_range_of_dominated_convergence (bound := fun k => ((1 : ℝ) / 2) ^ k)
      summable_geometric_two tendsto_id (fun k => ?_) ?_
    · simpa using (tendsto_natCast_div_add_atTop (1 : ℝ)).const_mul (((1 : ℝ) / 2) ^ k)
    · filter_upwards with N k _
      have hN : (N : ℝ) / (N + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc ((1 : ℝ) / 2) ^ k * (N / (N + 1)) ≤ ((1 : ℝ) / 2) ^ k * 1 :=
            mul_le_mul_of_nonneg_left hN (by positivity)
        _ = ((1 : ℝ) / 2) ^ k := mul_one _
  rwa [tsum_geometric_two] at h

example : Tendsto (fun N : ℕ => ∑ k ∈ range N, ((1 : ℝ) / 2) ^ k * (N / (N + 1))) atTop
    (𝓝 (∑' k : ℕ, ((1 : ℝ) / 2) ^ k)) := by
  refine tendsto_sum_range_of_le_geometric (C := 1) (r := 1 / 2) (by norm_num) (by norm_num)
    tendsto_id (fun k => ?_) ?_
  · simpa using (tendsto_natCast_div_add_atTop (1 : ℝ)).const_mul (((1 : ℝ) / 2) ^ k)
  · filter_upwards with N k _
    have hN : (N : ℝ) / (N + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    rw [abs_of_nonneg (by positivity), one_mul]
    calc ((1 : ℝ) / 2) ^ k * (N / (N + 1)) ≤ ((1 : ℝ) / 2) ^ k * 1 :=
          mul_le_mul_of_nonneg_left hN (by positivity)
      _ = ((1 : ℝ) / 2) ^ k := mul_one _

end MathlibExtTest.Analysis.Series.TanneryFiniteSums
