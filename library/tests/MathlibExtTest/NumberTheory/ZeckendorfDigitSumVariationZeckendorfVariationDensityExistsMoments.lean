/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckendorfVariationDensityExistsMoments

open MetaMathlibExt

example : ∃ μ : ℤ → ℝ,
    (∀ d : ℤ, Set.HasDensity
      {n : ℕ | ((Nat.zeckendorf (n + 1)).length : ℤ) - (Nat.zeckendorf n).length = d} (μ d)) ∧
    (Summable fun d : ℤ => ((d : ℝ) ^ 2) * μ d) ∧
    ∑' d : ℤ, (d : ℝ) * μ d = 0 := by
  obtain ⟨μ, hdensity, hmoments, hmean⟩ := zeckendorf_variation_density_exists_moments 1
  refine ⟨μ, hdensity, ?_, hmean⟩
  simpa only [sq_abs] using hmoments 2

example : ∃ μ : ℤ → ℝ, (∀ d : ℤ, 0 ≤ μ d) ∧ Summable μ ∧
    (Summable fun d : ℤ => |(d : ℝ)| ^ 3 * μ d) ∧
    ∑' d : ℤ, (d : ℝ) * μ d = 0 := by
  obtain ⟨μ, hdensity, hmoments, hmean⟩ := zeckendorf_variation_density_exists_moments 8
  refine ⟨μ, fun d => (hdensity d).nonneg, ?_, hmoments 3, hmean⟩
  simpa only [pow_zero, one_mul] using hmoments 0
