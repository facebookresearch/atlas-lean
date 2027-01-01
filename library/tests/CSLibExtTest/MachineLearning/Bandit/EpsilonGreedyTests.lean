/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.EpsilonGreedy
import CSLibExtTest.MachineLearning.ETC.ConcentrationTests

/-!
# Tests for ε-greedy

Two Gaussian arms with means `0` and `1` and variance `1`, which are `1`-subgaussian (the fixtures
of the explore-then-commit tests): the gaps are `Δ_0 = 1` and `Δ_1 = 0`.

* The constant schedule `ε = 1/2`: each arm is played at least `n/4` times in expectation, and the
  regret is at least `n/4`.
* The constant schedule `ε = 1/2`: the worse arm is played at most
  `∑_{t < n} (1/4 + (2/b) e^{-b t/4})` times in expectation, with `b = 1 - e^{-1/8}`.
* The schedule `min(1, 36/(t + 1))`, with `δ = 1` and `c = 18`: the regret is at most
  `18 (40 + log n)`.
-/

open Finset Real ProbabilityTheory Cslib.MachineLearning.Bandit
  Cslib.MachineLearning.Bandit.EpsilonGreedy CSLibExtTest.MachineLearning.ETC.Concentration
open scoped unitInterval

namespace CSLibExtTest.MachineLearning.Bandit.EpsilonGreedy

-- The two Gaussian arms with means `0` and `1` and variance `1`.
private noncomputable abbrev twoArms : StochasticBandit 2 := gaussianBandit ![0, 1]

-- Their rewards are `1`-subgaussian.
private theorem subgaussian (i : Fin 2) :
    HasSubgaussianMGF (fun x ↦ x - twoArms.mean i) 1 (twoArms.law i) := by
  rw [mean_gaussianBandit]
  exact hasSubgaussianMGF_gaussianReal_sub _

-- The two means.
private theorem means : twoArms.mean 0 = 0 ∧ twoArms.mean 1 = 1 := by
  simp [mean_gaussianBandit]

-- The best mean is `1`.
private theorem maxMean_twoArms : twoArms.maxMean = 1 := by
  refine le_antisymm (sup'_le _ _ fun i _ ↦ ?_) ?_
  · fin_cases i <;> simp [mean_gaussianBandit]
  · simpa [mean_gaussianBandit] using twoArms.mean_le_maxMean 1

-- The exploration probability `1/2`.
private noncomputable def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

private theorem coe_half : (half : ℝ) = 1 / 2 := rfl

-- With `ε = 1/2`, each arm is played at least `n/4` times in expectation.
example (n : ℕ) (j : Fin 2) :
    (n : ℝ) / 4 ≤ expectedPullCount (epsilonGreedy fun _ ↦ half) twoArms j n := by
  have h := (expectedPullCount_epsilonGreedy subgaussian (fun _ ↦ half) n).1 j
  simp only [sum_const, card_range, nsmul_eq_mul, coe_half] at h
  norm_num at h
  linarith

-- With `ε = 1/2`, the regret is at least `n/4`.
example (n : ℕ) : (n : ℝ) / 4 ≤ (epsilonGreedy fun _ ↦ half).expectedRegret twoArms n := by
  have h := (expectedRegret_epsilonGreedy subgaussian n).2 half
  simp only [maxMean_twoArms, means, Fin.sum_univ_two, coe_half] at h
  norm_num at h
  linarith

-- With `ε = 1/2`, the worse arm is played at most `∑_{t < n} (1/4 + (2/b) e^{-b t/4})` times.
example (n : ℕ) : expectedPullCount (epsilonGreedy fun _ ↦ half) twoArms 0 n ≤
    ∑ t ∈ range n, (1 / 4 + 2 / (1 - exp (-1 / 8)) * exp (-((1 - exp (-1 / 8)) * (t / 4)))) := by
  have h := (expectedPullCount_epsilonGreedy subgaussian (fun _ ↦ half) n).2.1 0
    (by rw [maxMean_twoArms, means.1]; norm_num)
  refine h.trans (le_of_eq (sum_congr rfl fun t _ ↦ ?_))
  simp only [maxMean_twoArms, means, coe_half, sum_const, card_range, nsmul_eq_mul]
  norm_num
  left; ring_nf

-- With `δ = 1` and `c = 18`, the schedule `min(1, 36/(t + 1))` has regret at most
-- `18 (40 + log n)`.
example (n : ℕ) :
    (epsilonGreedy fun t ↦ Set.projIcc 0 1 zero_le_one (18 * (2 : ℕ) / (t + 1))).expectedRegret
      twoArms n ≤ 18 * (40 + log n) := by
  have h := (expectedRegret_epsilonGreedy subgaussian n).1 1 18 one_pos (fun j hj ↦ by
    fin_cases j <;> simp [maxMean_twoArms, means] at hj ⊢) (by norm_num)
  refine h.trans (le_of_eq ?_)
  simp only [maxMean_twoArms, means, Fin.sum_univ_two]
  norm_num

end CSLibExtTest.MachineLearning.Bandit.EpsilonGreedy
