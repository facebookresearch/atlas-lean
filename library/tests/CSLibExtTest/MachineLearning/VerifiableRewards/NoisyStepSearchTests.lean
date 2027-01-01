/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.VerifiableRewards.NoisyStepSearch

/-!
# Tests for the noisy step search

Two positions and checks that are wrong with probability $1/5$, so that the contraction factor
is $1/2 + \sqrt{(1/5)(4/5)} = 9/10$.

* One check at $k = 1$ from uniform weights, when the position is $0$: the weights become
  $(2/3, 1/3)$ after a right reply and $(1/3, 2/3)$ after a wrong one, and the mean of the odds
  goes from $1$ to $4/5 \le 9/10$.
* With a balanced rule, the probability that a largest weight after $T$ checks is not at the
  position is at most $(9/10)^T$, and at most $1/100$ after $44$ checks.
-/

open Finset Real Cslib.MachineLearning.VerifiableRewards.NoisyStepSearch

namespace CSLibExtTest.MachineLearning.VerifiableRewards.NoisyStepSearch

/-- The square root in the contraction factor for checks wrong with probability `1/5`. -/
theorem sqrt_value : √((1 / 5 : ℝ) * (1 - 1 / 5)) = 2 / 5 := by
  rw [show (1 / 5 : ℝ) * (1 - 1 / 5) = (2 / 5) ^ 2 by norm_num, sqrt_sq (by norm_num)]

/-- **The contraction factor.** For checks wrong with probability `1/5` it is `9/10`. -/
theorem rate_value : 1 / 2 + √((1 / 5 : ℝ) * (1 - 1 / 5)) = 9 / 10 := by
  rw [sqrt_value]
  norm_num

/-- The fraction `a` for checks wrong with probability `1/5` is `1/3`. -/
theorem shrink_value : shrink (1 / 5) = 1 / 3 := by
  have h : √(1 - 1 / 5 : ℝ) = 2 * √(1 / 5) := by
    rw [show (1 - 1 / 5 : ℝ) = 2 ^ 2 * (1 / 5) by norm_num, sqrt_mul (by norm_num),
      sqrt_sq (by norm_num)]
  have hpos : 0 < √(1 / 5 : ℝ) := sqrt_pos.2 (by norm_num)
  rw [shrink, h]
  field_simp
  ring

/-- **One check by hand: the weights.** From uniform weights on two positions, the check at `1`
gives the weights `(2/3, 1/3)` after the reply yes and `(1/3, 2/3)` after the reply no. -/
theorem update_values :
    update (1 / 5) (fun _ : Fin 2 => 1 / 2) 1 true = ![2 / 3, 1 / 3] ∧
      update (1 / 5) (fun _ : Fin 2 => 1 / 2) 1 false = ![1 / 3, 2 / 3] := by
  refine ⟨funext fun q => ?_, funext fun q => ?_⟩ <;>
    fin_cases q <;> simp only [update, shrink_value] <;> norm_num [Fin.sum_univ_two]

/-- **One check by hand: the odds.** When the position is `0`, the mean of the odds after the
check at `1` is `4/5`, below `9/10` times the odds `1` of the uniform weights. -/
theorem one_check :
    checkMean (1 / 5) (0 : Fin 2) 1 (odds 0) (fun _ => 1 / 2) = 4 / 5 ∧
      odds (0 : Fin 2) (fun _ => (1 / 2 : ℝ)) = 1 := by
  have hA : partialMass (fun _ : Fin 2 => (1 / 2 : ℝ)) 1 = 1 / 2 := by
    rw [partialMass, show univ.filter (fun q : Fin 2 => q.val < 1) = {0} by decide]
    simp
  refine ⟨?_, by norm_num [odds]⟩
  rw [checkMean_odds (by norm_num) (by norm_num) (fun _ => by norm_num)
    (by simp) (by norm_num) 1, hA, sqrt_value]
  norm_num

/-- **The error after `T` checks.** With checks wrong with probability `1/5` on two positions,
there is a rule with which the probability that a largest weight after `T` checks is not at the
position is at most `(9/10)^T`; after `44` checks it is at most `1/100`. The proof chooses a
balanced rule; balance is not part of the statement. -/
theorem error_two_positions :
    ∃ (K : (Fin 2 → ℝ) → ℕ) (M : (Fin 2 → ℝ) → ℝ), ∀ s : Fin 2,
      (∀ T : ℕ, meanAfter (1 / 5) s K M T (fun w => if ∃ q, q ≠ s ∧ ∀ j, w j ≤ w q then 1 else 0)
        (fun _ => 1 / 2) ≤ (9 / 10) ^ T) ∧
      meanAfter (1 / 5) s K M 44 (fun w => if ∃ q, q ≠ s ∧ ∀ j, w j ≤ w q then 1 else 0)
        (fun _ => 1 / 2) ≤ 1 / 100 := by
  obtain ⟨K, M, hKM⟩ := exists_balanced_rule 2
  have hKM' : ∀ w : Fin 2 → ℝ, (∀ q, 0 ≤ w q) → ∑ q, w q = 1 → 0 ≤ M w ∧ M w ≤ 1 ∧
      M w * partialMass w (K w) + (1 - M w) * partialMass w (K w + 1) = 1 / 2 :=
    fun w h0 h1 => (hKM w h0 h1).2
  refine ⟨K, M, fun s => ⟨fun T => ?_, ?_⟩⟩
  · have h := (noisy_search (n := 2) (ε := 1 / 5) (by norm_num) (by norm_num) hKM' s T).2
    rw [rate_value] at h
    norm_num at h ⊢
    exact h
  · have h := (noisy_search (n := 2) (ε := 1 / 5) (by norm_num) (by norm_num) hKM' s 44).2
    rw [rate_value] at h
    refine h.trans ?_
    norm_num

end CSLibExtTest.MachineLearning.VerifiableRewards.NoisyStepSearch
