/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.ExplorationSchedule
import CSLibExtTest.MachineLearning.ETC.ConcentrationTests

/-!
# Tests for exploring on a fixed schedule

Two Gaussian arms with means `0` and `1` and variance `1`, which are `1`-subgaussian (the fixtures
of the explore-then-commit tests): the gaps are `Δ_0 = 1` and `Δ_1 = 0`.

* The constant schedule `m = 2` over `4` rounds: `R_4 ≤ 2 + 4 e^{-1/2}`.
* The schedule `⌈8 log t⌉`, with `δ = 1`: `R_n ≤ 8 log n + 3` for every `n`.
* The schedule `⌈(log t)²⌉`: `R_n ≤ (log n)² + 1 + 2 e^4` for every `n`.
-/

open Finset Real ProbabilityTheory Cslib.MachineLearning.Bandit
  Cslib.MachineLearning.Bandit.ExplorationSchedule CSLibExtTest.MachineLearning.ETC.Concentration

namespace CSLibExtTest.MachineLearning.Bandit.ExplorationSchedule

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

-- The constant schedule `2` over `4` rounds.
example : regret twoArms (schedule fun _ ↦ 2) 4 ≤ 2 + 4 * exp (-1 / 2) := by
  have h := regret_schedule_le (ν := twoArms) subgaussian
    (m := fun _ ↦ 2) (fun _ _ _ ↦ le_rfl) 4
  refine h.trans (le_of_eq ?_)
  simp only [maxMean_twoArms, means, Fin.sum_univ_two, sum_const, card_range]
  norm_num

-- The schedule `⌈8 log t⌉`: every positive gap is at least `δ = 1`.
example (n : ℕ) :
    regret twoArms (schedule fun t ↦ ⌈8 / 1 ^ 2 * log t⌉₊) n ≤ 8 * log n + 3 := by
  have h := (regret_schedule_log_le (ν := twoArms) subgaussian
    n).1 1 one_pos (fun i hi ↦ by
      fin_cases i <;> simp [maxMean_twoArms, means] at hi ⊢)
  refine h.trans (le_of_eq ?_)
  simp only [maxMean_twoArms, means, Fin.sum_univ_two]
  norm_num

-- The schedule `⌈(log t)²⌉`.
example (n : ℕ) :
    regret twoArms (schedule fun t ↦ ⌈log t ^ 2⌉₊) n ≤ log n ^ 2 + 1 + 2 * exp 4 := by
  have h := (regret_schedule_log_le (ν := twoArms) subgaussian
    n).2
  refine h.trans (le_of_eq ?_)
  simp only [maxMean_twoArms, means, Fin.sum_univ_two]
  norm_num

end CSLibExtTest.MachineLearning.Bandit.ExplorationSchedule
