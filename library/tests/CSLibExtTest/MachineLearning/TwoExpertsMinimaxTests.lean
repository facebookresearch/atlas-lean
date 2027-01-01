/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.TwoExpertsMinimax
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Tests for the exact price of two experts

* No rounds: the value is $0$ and every policy has regret $0$.
* Exact values: $V_1 = V_2 = 1/2$, $V_3 = V_4 = 3/4$ and $V_{10} = 315/256$.
* The lower bound $\sqrt{T/8}$ is attained at $T = 2$ and the upper bound $\sqrt{T}/2$ at $T = 1$.
* For every $T$, the value is at most $\sqrt{T \log 2 / 2}$, the bound of Hedge with the tuned rate
  for two experts, and at least $\sqrt{T}/(2e)$.
* $T = 4$ rounds of ones: the policy with weight $1/2$ on each expert has regret $2$, and the
  equalizing policy has regret $3/4$.
* Some policy attains the least worst-case regret.

Every hypothesis is proved.
-/

open Finset Convexity
open MathlibExt.GameTheory.Regret.BalancedAdversary
open Cslib.MachineLearning.TwoExpertsMinimax

namespace CSLibExtTest.MachineLearning.TwoExpertsMinimax

-- No rounds: the value is `0`.
example : minimaxValue 0 = 0 := by
  simpa using (minimaxValue_closed_form 0 0).1

-- No rounds: every policy has regret `0` on the empty sequence.
example (π : Policy (Fin 2) 0) (y : Fin 0 → Bool) : policyRegret π (outcomeLosses y) = 0 := by
  have h := sum_policyRegret_div 0 π
  rw [show minimaxValue 0 = 0 by simpa using (minimaxValue_closed_form 0 0).1] at h
  rw [Fintype.sum_unique, pow_zero, div_one] at h
  rw [Subsingleton.elim y default]
  exact h

-- `V₁ = 1/2`.
example : minimaxValue 1 = 1 / 2 := by
  have := (minimaxValue_closed_form 0 0).2.1
  norm_num at this
  exact this

-- `V₂ = 1/2`.
example : minimaxValue 2 = 1 / 2 := by
  have := (minimaxValue_closed_form 1 0).1
  norm_num at this
  exact this

-- `V₃ = 3/4`.
example : minimaxValue 3 = 3 / 4 := by
  have := (minimaxValue_closed_form 1 0).2.1
  norm_num [Nat.choose] at this
  exact this

-- `V₄ = 3/4`.
example : minimaxValue 4 = 3 / 4 := by
  have h3 := (minimaxValue_closed_form 1 0).2.1
  have h34 := (minimaxValue_closed_form 1 0).2.2.1
  norm_num [Nat.choose] at h3 h34
  rw [← h34, h3]

-- `V₁₀ = 5 · 252 / 4⁵ = 315/256`.
example : minimaxValue 10 = 315 / 256 := by
  have := (minimaxValue_closed_form 5 0).1
  norm_num [Nat.choose] at this
  rw [this]

-- The lower bound `√(T/8)` is attained at `T = 2`.
example : √((2 : ℕ) / 8 : ℝ) = minimaxValue 2 := by
  have := (minimaxValue_closed_form 1 0).1
  norm_num at this
  rw [this, show ((2 : ℕ) : ℝ) / 8 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

-- The upper bound `√T / 2` is attained at `T = 1`.
example : minimaxValue 1 = √((1 : ℕ) : ℝ) / 2 := by
  have := (minimaxValue_closed_form 0 0).2.1
  norm_num at this
  rw [this]
  norm_num

-- The value is at most `√(T log 2 / 2)`, the bound of tuned Hedge for two experts.
example (T : ℕ) : minimaxValue T ≤ √(T * Real.log 2 / 2) := by
  refine (minimaxValue_closed_form 0 T).2.2.2.2.trans ?_
  have hlog : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  rw [show √(T : ℝ) / 2 = √((T : ℝ) / 4) by
    rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]]
  apply Real.sqrt_le_sqrt
  have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  nlinarith

-- The value is at least `√T / (2e)`.
example (T : ℕ) : √(T : ℝ) / (2 * Real.exp 1) ≤ minimaxValue T := by
  refine le_trans ?_ (minimaxValue_closed_form 0 T).2.2.2.1
  have he : (2 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 8)]
  apply div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity)
  rw [Real.sqrt_le_iff]
  constructor
  · positivity
  · nlinarith

/-- **The policy with weight $1/2$ on each expert.** For a horizon $T \ge 0$, the policy that puts
weight $1/2$ on each of two experts in every round, whatever the earlier losses.

Source: introduced here as an example. -/
noncomputable def halfPolicy (T : ℕ) : Policy (Fin 2) T := fun _ _ ↦
  StdSimplex.ofWeights ![1 / 2, 1 / 2] (fun i ↦ by fin_cases i <;> norm_num) (by norm_num)

-- `T = 4` rounds of ones: the policy with weight `1/2` on each expert has regret `2`.
example : policyRegret (halfPolicy 4) (outcomeLosses fun _ ↦ true) = 2 := by
  rw [policyRegret_outcomeLosses]
  simp [halfPolicy]
  norm_num

-- `T = 4` rounds of ones: the equalizing policy has regret `3/4`.
example : policyRegret (equalizer 4) (outcomeLosses fun _ ↦ true) = 3 / 4 := by
  have h3 := (minimaxValue_closed_form 1 0).2.1
  have h34 := (minimaxValue_closed_form 1 0).2.2.1
  norm_num [Nat.choose] at h3 h34
  rw [policyRegret_equalizer, ← h34, h3]

-- Some policy attains the least worst-case regret.
example (T : ℕ) : ∃ π : Policy (Fin 2) T,
    (⨆ y, policyRegret π (outcomeLosses y)) =
      ⨅ π' : Policy (Fin 2) T, ⨆ y, policyRegret π' (outcomeLosses y) := by
  obtain ⟨-, h, h'⟩ := minimaxValue_eq_iInf_iSup T
  exact ⟨equalizer T, h'.trans h.symm⟩

end CSLibExtTest.MachineLearning.TwoExpertsMinimax
