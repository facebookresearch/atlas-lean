/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.KnownBestValue
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Tactic

/-!
# Bounded regret when the best value and the gap are known: tests

Two arms, coins paying `1` or `0` with probabilities `1/2` and `1/4`, so the best mean is `1/2` and
the gap is `1/4`. With `Δ = 1/4`, the policy that sweeps all the arms in order and, after each
complete sweep, plays the first arm that looks good if there is one, plays the second arm at most
`1 + 64` times on average, and its regret is at most `(1/4) (1 + 64)`, at every horizon.
-/

namespace CSLibExtTest.MachineLearning.Bandit.KnownBestValueTests

open MeasureTheory ProbabilityTheory Cslib.MachineLearning.Bandit
  Cslib.MachineLearning.Bandit.KnownBestValue

-- The probabilities `1/2` and `1/4` of the two coins.
private noncomputable def prob : Fin 2 → unitInterval :=
  ![⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 4, by norm_num, by norm_num⟩]

-- Two coins paying `1` or `0`.
private noncomputable def coins : StochasticBandit 2 where
  law i := bernoulliMeasure (1 : ℝ) 0 (prob i)
  isProbabilityMeasure_law _ := inferInstance

private theorem mean_coins (i : Fin 2) : coins.mean i = (prob i : ℝ) := by
  simp [StochasticBandit.mean, coins, integral_bernoulliMeasure]

private theorem maxMean_coins : coins.maxMean = 1 / 2 := by
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
  · fin_cases i <;> norm_num [mean_coins, prob]
  · have := coins.mean_le_maxMean 0
    rw [mean_coins] at this
    simpa [prob] using this

-- The rewards of the coins lie in `[0, 1]`.
private theorem coins_mem_Icc : ∀ i, ∀ᵐ r ∂coins.law i, r ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
  rw [ae_iff]
  exact bernoulliMeasure_apply_of_notMem_of_notMem _ measurableSet_Icc.compl (by simp) (by simp)

-- The gap of the second coin is `1/4`.
private theorem coins_gap : ∀ i, coins.mean i < coins.maxMean →
    coins.mean i ≤ coins.maxMean - 1 / 4 := fun i ↦ by
  fin_cases i <;> norm_num [mean_coins, maxMean_coins, prob]

-- The bounds of the theorem for these coins.
private theorem bounds :
    (∀ i, coins.mean i < coins.maxMean → ∀ n,
      ∫ h, (pullCount i h : ℝ) ∂canonicalLaw coins (knownBestPolicy coins.maxMean (1 / 4)) n ≤
        1 + 4 / (1 / 4) ^ 2) ∧
    ∀ n, regret coins (knownBestPolicy coins.maxMean (1 / 4)) n ≤
      ∑ i, (coins.maxMean - coins.mean i) * (1 + 4 / (1 / 4) ^ 2) :=
  integral_pullCount_le_and_regret_le coins_mem_Icc (by norm_num) coins_gap
    (fun t ↦ (isKnownBestPolicy_knownBestArm coins.maxMean (1 / 4)).2 t)
    (isKnownBestPolicy_knownBestArm coins.maxMean (1 / 4)).1 (fun _ ↦ rfl)

example (n : ℕ) :
    ∫ h, (pullCount 1 h : ℝ) ∂canonicalLaw coins (knownBestPolicy coins.maxMean (1 / 4)) n ≤
      65 :=
  (bounds.1 1 (by norm_num [mean_coins, maxMean_coins, prob]) n).trans_eq (by norm_num)

example (n : ℕ) : regret coins (knownBestPolicy coins.maxMean (1 / 4)) n ≤ 1 / 4 * (1 + 64) := by
  refine (bounds.2 n).trans_eq ?_
  rw [Fin.sum_univ_two, mean_coins, mean_coins, maxMean_coins]
  norm_num [prob]

end CSLibExtTest.MachineLearning.Bandit.KnownBestValueTests
