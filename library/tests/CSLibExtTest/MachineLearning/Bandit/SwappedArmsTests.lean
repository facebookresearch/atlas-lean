/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.SwappedArms
import Mathlib.Tactic

/-!
# Tests for two arms whose laws are known up to their order

* No rounds, with three outcomes: every policy has the value $0$.
* Two Bernoulli arms with the success probabilities $3/4$ and $1/4$ in an unknown order, equal
  prior weights $1/2$, two rounds: the greedy policy has the value $9/8$, no deterministic policy
  has a larger value, and its expected number of plays of the better arm is $5/4$, in agreement
  with the identity $9/8 = 2 \cdot 1/4 + (3/4 - 1/4) \cdot 5/4$.
* Equal laws of total mass $1$: every policy has the value $(w_0 + w_1)n\mu$.
* The example without the swap structure: for two rounds the greedy policy beats trying once; for
  three rounds trying once, with the value $8/5$, beats the greedy policy, with the value $3/2$.

The Bernoulli instance proves all its hypotheses. The equal-laws test assumes that the common
table has total mass $1$.
-/

open Cslib.MachineLearning.Bandit.SwappedArms

namespace CSLibExtTest.MachineLearning.Bandit.SwappedArms

-- No rounds: every policy has the value `0`.
example (law : Fin 2 → Fin 2 → Fin 3 → ℝ) (rew : Fin 3 → ℝ) (σ : Policy (Fin 3))
    (w : Fin 2 → ℝ) : value law rew σ w 0 = 0 := rfl

-- The success law `3/4` (outcome `1` pays `1`).
noncomputable def good : Fin 2 → ℝ := ![1 / 4, 3 / 4]

-- The success law `1/4`.
noncomputable def bad : Fin 2 → ℝ := ![3 / 4, 1 / 4]

-- The reward of an outcome.
def coin : Fin 2 → ℝ := ![0, 1]

-- Equal prior weights.
noncomputable def half : Fin 2 → ℝ := ![1 / 2, 1 / 2]

-- Two rounds: the greedy policy has the value `9/8`.
theorem value_greedy_two :
    value (swapLaw good bad) coin (greedy (swapLaw good bad) half) half 2 = 9 / 8 := by
  simp [value, greedy, posterior, swapLaw, Policy.after, Fin.sum_univ_two, good, bad, coin, half]
  norm_num

-- No deterministic policy has a larger value over two rounds.
example (σ : Policy (Fin 2)) : value (swapLaw good bad) coin σ half 2 ≤ 9 / 8 := by
  have h := (isGreatest_value_greedy (f := good) (g := bad)
    (fun r => by fin_cases r <;> norm_num [good]) (fun r => by fin_cases r <;> norm_num [bad])
    (by norm_num [good, Fin.sum_univ_two]) (by norm_num [bad, Fin.sum_univ_two]) coin
    (by norm_num [good, bad, coin, Fin.sum_univ_two])
    (w := half) (fun k => by fin_cases k <;> norm_num [half]) 2).2 ⟨σ, rfl⟩
  rwa [value_greedy_two] at h

-- Two rounds: the greedy policy plays the better arm `5/4` times in expectation.
example : goodPlays (swapLaw good bad) (greedy (swapLaw good bad) half) half 2 = 5 / 4 := by
  simp [goodPlays, greedy, posterior, swapLaw, Policy.after, Fin.sum_univ_two, good, bad, half]
  norm_num

-- The identity of the value with the plays of the better arm, in this instance.
example : value (swapLaw good bad) coin (greedy (swapLaw good bad) half) half 2 =
    (half 0 + half 1) * 2 * (1 / 4) + (3 / 4 - 1 / 4) *
      goodPlays (swapLaw good bad) (greedy (swapLaw good bad) half) half 2 := by
  have h := value_eq_goodPlays (f := good) (g := bad) (by norm_num [good, Fin.sum_univ_two])
    (by norm_num [bad, Fin.sum_univ_two]) coin (greedy (swapLaw good bad) half) half 2
  have hF : ∑ r, good r * coin r = 3 / 4 := by norm_num [good, coin, Fin.sum_univ_two]
  have hG : ∑ r, bad r * coin r = 1 / 4 := by norm_num [bad, coin, Fin.sum_univ_two]
  rw [hF, hG] at h
  rw [h]
  push_cast
  ring

-- Equal laws: every policy has the value `(w₀ + w₁) n μ`.
example {R : Type*} [Fintype R] (f : R → ℝ) (hf : ∑ r, f r = 1) (rew : R → ℝ)
    (σ : Policy R) (w : Fin 2 → ℝ) (n : ℕ) :
    value (swapLaw f f) rew σ w n = (w 0 + w 1) * n * ∑ r, f r * rew r := by
  rw [value_eq_goodPlays hf hf, sub_self, zero_mul, add_zero]

-- The example: for two rounds the greedy policy is better than trying once.
example : value exampleLaw exampleReward tryOnce examplePrior 2 <
    value exampleLaw exampleReward (greedy exampleLaw examplePrior) examplePrior 2 := by
  rw [greedy_not_optimal_example.1, greedy_not_optimal_example.2.1 2 (by norm_num)]
  norm_num

-- The example: for three rounds trying once, with the value `8/5`, beats the greedy policy.
example : value exampleLaw exampleReward tryOnce examplePrior 3 = 8 / 5 ∧
    value exampleLaw exampleReward (greedy exampleLaw examplePrior) examplePrior 3 = 3 / 2 ∧
    value exampleLaw exampleReward (greedy exampleLaw examplePrior) examplePrior 3 <
      value exampleLaw exampleReward tryOnce examplePrior 3 := by
  refine ⟨?_, ?_, greedy_not_optimal_example.2.2 3 le_rfl⟩
  · rw [greedy_not_optimal_example.2.1 3 (by norm_num)]
    norm_num
  · rw [greedy_not_optimal_example.1]
    norm_num

end CSLibExtTest.MachineLearning.Bandit.SwappedArms
