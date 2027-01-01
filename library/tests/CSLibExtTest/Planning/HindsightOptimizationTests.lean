/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Planning.HindsightOptimization
import Mathlib.Tactic.NormNum

/-!
# Tests for hindsight optimization on the doors problem

The examples evaluate, for $e = 0.99$ and $n = 100$ doors, the hindsight scores over three sampled
futures, the choice of the planner, the mean payment $0.01$ of every policy that enters and the
largest mean payment $0.99$; the mean payment $1$ of entering with one door; and the hindsight score
$0$ over an empty family of samples, where the mean divides by $0$. No example assumes a
hypothesis.
-/

namespace Cslib.Planning.HindsightOptimization

/-- For $e = 0.99$ and $100$ doors, over the three sampled futures $3, 7, 7$, the hindsight score
of entering is $1$ and that of taking is $0.99$. -/
example : hindsightScore (0.99 : ℝ) (![3, 7, 7] : Fin 3 → Fin 100) .enter = 1 ∧
    hindsightScore (0.99 : ℝ) (![3, 7, 7] : Fin 3 → Fin 100) .take = 0.99 :=
  hindsightScore_doors _ (by norm_num) _

/-- For $e = 0.99$ and $100$ doors, over the three sampled futures $3, 7, 7$, every first choice of
largest hindsight score is to enter. -/
example : ∀ c, (∀ c', hindsightScore (0.99 : ℝ) (![3, 7, 7] : Fin 3 → Fin 100) c' ≤
    hindsightScore (0.99 : ℝ) (![3, 7, 7] : Fin 3 → Fin 100) c) → c = .enter :=
  (hindsight_doors (by norm_num) (by norm_num) _).1

/-- For $e = 0.99$ and $100$ doors, the policy that enters and opens the door $7$ has mean payment
$0.01$, and the largest mean payment of a policy is $0.99$. -/
example : meanPayment 0.99 100 .enter 7 = 0.01 ∧
    (∀ c d, meanPayment 0.99 100 c d ≤ 0.99) ∧ ∃ c d, meanPayment 0.99 100 c d = 0.99 := by
  obtain ⟨-, h2, h3, h4⟩ := meanPayment_doors (0.99 : ℝ) (n := 100) (by norm_num)
  have hm : max (0.99 : ℝ) (1 / (100 : ℕ)) = 0.99 := by norm_num
  rw [hm] at h3 h4
  exact ⟨by rw [h2]; norm_num, h3, h4⟩

/-- With one door, the policy that enters has mean payment $1$. -/
example : meanPayment 0.99 1 .enter 0 = 1 := by
  rw [(meanPayment_doors (0.99 : ℝ) (n := 1) le_rfl).2.1 0]
  norm_num

/-- Over an empty family of sampled futures, the hindsight score of entering is $0$. -/
example : hindsightScore (0.99 : ℝ) (Fin.elim0 : Fin 0 → Fin 100) .enter = 0 := by
  simp [hindsightScore, MathlibExt.Probability.FiniteProbability.sampleMean_eq_sum_div]

end Cslib.Planning.HindsightOptimization
