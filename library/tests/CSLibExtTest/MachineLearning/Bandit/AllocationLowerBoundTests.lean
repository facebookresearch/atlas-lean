/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.AllocationLowerBound
import CSLibExt.MachineLearning.Bandit.TrackAndStopEstimates

/-!
# Lower bound for adaptive allocation: tests

* For `n = 1600`: `√n = 40`, `⌈√n / 8⌉ = 5`, so the second mean is `0` or `1/10` and the regret
  bound is `1 / 25600000`.
* The empirical means, the average reward of each arm (`0` for an arm never pulled), are a
  special case of the estimates.
-/

public section

namespace CSLibExtTest.MachineLearning.Bandit.AllocationLowerBoundTests

open MeasureTheory Cslib.MachineLearning.Bandit

-- For `n = 1600` the second mean is `0` or `1/10` and the bound is `1 / 25600000`.
example (π : Policy 2) (est : History 2 1600 → Fin 2 → ℝ) :
    ∃ p q : unitInterval, ((q : ℝ) = 0 ∨ (q : ℝ) = 1 / 10) ∧ ∃ k : Fin 2, 1 / 25600000 ≤
      ∫ h, (est h k - (![p, q] k : ℝ)) ^ 2
          ∂canonicalLaw (bernoulliEnvironment fun j ↦ (![p, q] j : ℝ)) π 1600 -
        ((p : ℝ) * (1 - p) + q * (1 - q)) / 1600 := by
  obtain ⟨p, q, hq, k, hk⟩ := exists_le_estimation_regret le_rfl π est
  have hs : √((1600 : ℕ) : ℝ) = 40 := by
    rw [show ((1600 : ℕ) : ℝ) = 40 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hc : ⌈(40 : ℝ) / 8⌉₊ = 5 := by norm_num
  rw [hs] at hq hk
  rw [hc] at hq
  refine ⟨p, q, ?_, k, ?_⟩
  · rcases hq with hq | hq
    · exact Or.inl hq
    · right
      rw [hq]
      norm_num
  · norm_num at hk
    exact hk

-- The empirical means are a special case of the estimates.
example {n : ℕ} (hn : 1600 ≤ n) (π : Policy 2) :
    ∃ p q : unitInterval, ((q : ℝ) = 0 ∨ (q : ℝ) = 1 / (2 * (⌈√(n : ℝ) / 8⌉₊ : ℝ))) ∧
      ∃ k : Fin 2, 1 / (400 * n * √(n : ℝ)) ≤
        ∫ h, (empiricalArmMeans h k - (![p, q] k : ℝ)) ^ 2
            ∂canonicalLaw (bernoulliEnvironment fun j ↦ (![p, q] j : ℝ)) π n -
          ((p : ℝ) * (1 - p) + q * (1 - q)) / n :=
  exists_le_estimation_regret hn π empiricalArmMeans

end CSLibExtTest.MachineLearning.Bandit.AllocationLowerBoundTests
