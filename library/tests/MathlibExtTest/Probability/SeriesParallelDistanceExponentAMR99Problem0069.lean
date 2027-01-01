/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.SeriesParallelDistanceExponentAMR99Problem0069

namespace MathlibExtTest.Probability.SeriesParallelDistanceExponentAMR99Problem0069

open MathlibExt.Probability.SeriesParallelDistanceExponentAMR99Problem0069Wanted

open Filter Topology MeasureTheory

example (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, expectedDistance (1 / 2) n < Real.exp (δ * n) := by
  obtain ⟨α, hlim, hcrit, _⟩ := seriesParallelDistanceExponent_holds
  have h := hlim (1 / 2) (by constructor <;> norm_num)
  rw [hcrit] at h
  filter_upwards [h.eventually_lt_const hδ, eventually_gt_atTop (0 : ℕ)] with n hn hn'
  have hpos : 0 < (n : ℝ) := by exact_mod_cast hn'
  by_cases hd : 0 < expectedDistance (1 / 2) n
  · exact (Real.log_lt_iff_lt_exp hd).mp ((div_lt_iff₀ hpos).mp hn)
  · exact (le_of_not_gt hd).trans_lt (Real.exp_pos _)

example : ∃ α : ℝ → ℝ,
    (∀ p ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n : ℕ => Real.log (expectedDistance p n) / n) atTop (𝓝 (α p))) ∧
    ∀ᶠ ε : ℝ in 𝓝[>] 0, (Real.pi / (2 * Real.sqrt 6)) * Real.sqrt ε < α (1 / 2 + ε) := by
  obtain ⟨α, hlim, _, hsuper⟩ := seriesParallelDistanceExponent_holds
  refine ⟨α, hlim, ?_⟩
  have hlt : Real.pi / (2 * Real.sqrt 6) < Real.pi / Real.sqrt 6 := by
    apply div_lt_div_of_pos_left Real.pi_pos (by positivity)
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)]
  filter_upwards [hsuper.eventually_const_lt hlt, self_mem_nhdsWithin] with ε hε hpos
  exact (lt_div_iff₀ (Real.sqrt_pos.mpr hpos)).mp hε

end MathlibExtTest.Probability.SeriesParallelDistanceExponentAMR99Problem0069
