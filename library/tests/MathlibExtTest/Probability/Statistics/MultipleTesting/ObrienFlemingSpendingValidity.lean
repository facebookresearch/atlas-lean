/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.MultipleTesting.ObrienFlemingSpendingValidity

@[expose] public section

open Filter Topology ProbabilityTheory MathlibExt.Probability.Statistics.MultipleTesting

namespace MathlibExtTest.Probability.Statistics.MultipleTesting.ObrienFlemingSpendingValidity

/-- At level `α = 1/20` the two-sided O'Brien–Fleming function spends `1/20` at time `1`, is an
alpha-spending function for that level, and is strictly increasing on `[0, 1]`. -/
example :
    (obrienFlemingSpending false (1 / 20) ⟨by norm_num, by norm_num⟩).1 1 = 1 / 20 ∧
      IsAlphaSpendingFunction (1 / 20)
        (obrienFlemingSpending false (1 / 20) ⟨by norm_num, by norm_num⟩).1 ∧
      StrictMonoOn (obrienFlemingSpending false (1 / 20) ⟨by norm_num, by norm_num⟩).1
        (Set.Icc 0 1) := by
  have h := obrienFlemingSpending_valid_and_conservative (α := 1 / 20) ⟨by norm_num, by norm_num⟩
  exact ⟨h.1.2.2.2.1, h.1.2.2.2.2, h.1.2.1⟩

/-- At level `α = 1/20`, `t⁻² α*_OF(t) → 0` as `t → 0⁺`. -/
example :
    Tendsto (fun t : ℝ => t ^ (-2 : ℝ) *
      (obrienFlemingSpending false (1 / 20) ⟨by norm_num, by norm_num⟩).1 t) (𝓝[>] 0) (𝓝 0) :=
  (obrienFlemingSpending_valid_and_conservative (α := 1 / 20) ⟨by norm_num, by norm_num⟩).2.1 2
    two_pos

/-- At level `α = 1/20`, early on O'Brien–Fleming spends less than the linear function `t / 20`,
which spends less than the Pocock-type function. -/
example : ∃ t₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Ioo (0 : ℝ) t₀,
    (obrienFlemingSpending false (1 / 20) ⟨by norm_num, by norm_num⟩).1 t < 1 / 20 * t ∧
      1 / 20 * t < pocockSpending (1 / 20) t :=
  (obrienFlemingSpending_valid_and_conservative (α := 1 / 20) ⟨by norm_num, by norm_num⟩).2.2.2

end MathlibExtTest.Probability.Statistics.MultipleTesting.ObrienFlemingSpendingValidity
