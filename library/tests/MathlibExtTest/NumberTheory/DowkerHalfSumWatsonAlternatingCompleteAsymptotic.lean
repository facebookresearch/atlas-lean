/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DowkerHalfSumWatsonAlternatingCompleteAsymptotic

open MetaMathlibExt Real

-- For `N = 2` the main part is `2 n log 2 / π + π / (12 n)` and the error is `O(n⁻³)`.
example : ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, Even n → 2 ≤ n →
    |watsonAlternatingCosecantSum n - (2 * n * log 2 / π + π / (12 * n))| ≤ K / (n : ℝ) ^ 3 := by
  obtain ⟨K, hK, hb⟩ := watson_alternating_complete_asymptotic 2 le_rfl
  refine ⟨K, hK, fun n hn hn2 => ?_⟩
  have hmain : watsonAlternatingMain 2 n = 2 * n * log 2 / π + π / (12 * n) := by
    simp [watsonAlternatingMain, bernoulli_two]
    ring
  simpa [hmain] using hb n hn hn2

-- For `N = 3` the error bound at `n = 4` is a fixed multiple of `4⁻⁵`.
example : ∃ K : ℝ, 0 ≤ K ∧
    |watsonAlternatingCosecantSum 4 - watsonAlternatingMain 3 4| ≤ K / 1024 := by
  obtain ⟨K, hK, hb⟩ := watson_alternating_complete_asymptotic 3 (by norm_num)
  refine ⟨K, hK, ?_⟩
  have h := hb 4 (by decide) (by norm_num)
  norm_num at h
  exact h

-- The theorem at `N = 3`: the error is `O(n⁻⁵)`.
example : ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, Even n → 2 ≤ n →
    |watsonAlternatingCosecantSum n - watsonAlternatingMain 3 n| ≤ K / (n : ℝ) ^ 5 :=
  watson_alternating_complete_asymptotic 3 (by norm_num)
