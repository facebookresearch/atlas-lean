/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.StratifiedSamplingLowerBound

/-!
# Lower bound for adaptive stratified sampling: tests

* For `k = 1` and `n = 64000`, the mean of the stratum of small variance is `p = 1/1600`.
* The theorem applied to the policy that samples the strata in turn (the uniform allocation), for
  `k = 1` and `n = 64000`.
-/

public section

namespace CSLibExtTest.MachineLearning.Bandit.StratifiedSamplingLowerBoundTests

open MeasureTheory ProbabilityTheory Cslib.MachineLearning.Bandit

-- For `k = 1` and `n = 64000`, `p = (1/64000)^(2/3) = 1/1600`.
theorem p_eq : ((1 : ℝ) / (64000 : ℕ)) ^ ((2 : ℝ) / 3) = 1 / 1600 := by
  rw [show ((1 : ℝ) / (64000 : ℕ)) = (1 / 40) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num)]
  norm_num

/-- The policy that samples the strata in turn, the stratum `t mod K` at the round `t`: the
uniform allocation. -/
noncomputable def uniformPolicy (K : ℕ) [NeZero K] : Policy K :=
  ⟨fun t ↦ Kernel.const (History K t) (Measure.dirac ⟨t % K, Nat.mod_lt _ (NeZero.pos K)⟩),
    fun _ ↦ inferInstance⟩

-- The theorem applied to the uniform policy with two strata and `64000` samples.
example : ∃ ε : Fin 1 → Bool,
    let θ := stratumMeans 1 (1 / 1600) ε
    1 / 100 * (1 : ℝ) ^ ((1 : ℝ) / 3) / ((64000 : ℕ) : ℝ) ^ ((4 : ℝ) / 3) ≤
      ∫ h, ∑ i, (1 / (1 + 1 : ℝ)) ^ 2 * (θ i * (1 - θ i)) / max (pullCount i h : ℝ) 1
          ∂canonicalLaw (bernoulliEnvironment θ) (uniformPolicy (1 + 1)) 64000 -
        (∑ i, 1 / (1 + 1 : ℝ) * √(θ i * (1 - θ i))) ^ 2 / ((64000 : ℕ) : ℝ) := by
  have h := exists_le_stratified_regret (k := 1) (n := 64000) le_rfl le_rfl (uniformPolicy (1 + 1))
  simp only [Nat.cast_one] at h
  rw [p_eq] at h
  exact h

end CSLibExtTest.MachineLearning.Bandit.StratifiedSamplingLowerBoundTests
