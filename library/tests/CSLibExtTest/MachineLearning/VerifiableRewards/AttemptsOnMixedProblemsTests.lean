/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.VerifiableRewards.AttemptsOnMixedProblems
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for many attempts on problems of different difficulty

* One problem: the unsolved share is `(1 - p) ^ k`, and the lower bound is attained.
* Two problems with success probabilities `1/2` and `1/10` and equal weights: the unsolved
  shares after `2` and `10` attempts, against the bound from the mean success probability `3/10`.
* A problem with success probability `0`: the conditional success rate tends to `0`.
* The law with density `b θ ^ (b - 1)`: for `b = 1` the unsolved share after `k` attempts is
  `1/(k + 1)`, and for `b = 1/2` four times more attempts asymptotically halve it.
-/

open Finset Filter Topology
open Cslib.MachineLearning.VerifiableRewards.AttemptsOnMixedProblems

namespace CSLibExtTest.MachineLearning.VerifiableRewards.AttemptsOnMixedProblems

/-! ### One problem -/

-- With one problem of weight `1` the unsolved share is `(1 - p) ^ k`, equal to the lower bound.
example (q : ℝ) (hq : q ≤ 1) (k : ℕ) :
    unsolvedShare (fun _ : Unit ↦ 1) (fun _ ↦ q) k = (1 - q) ^ k ∧
      (1 - ∑ _x : Unit, 1 * q) ^ k ≤ unsolvedShare (fun _ : Unit ↦ 1) (fun _ ↦ q) k := by
  refine ⟨by simp [unsolvedShare], ?_⟩
  exact (pow_one_sub_mean_le_unsolvedShare (fun _ ↦ zero_le_one) (by simp) (fun _ ↦ hq) k).2.1

/-! ### Two problems -/

private noncomputable def ω₂ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
private noncomputable def p₂ : Fin 2 → ℝ := ![1 / 2, 1 / 10]

private theorem ω₂_nonneg : ∀ x, 0 ≤ ω₂ x := fun x ↦ by fin_cases x <;> simp [ω₂]
private theorem ω₂_sum : ∑ x, ω₂ x = 1 := by simp [ω₂, Fin.sum_univ_two]; norm_num
private theorem p₂_le : ∀ x, p₂ x ≤ 1 := fun x ↦ by fin_cases x <;> simp [p₂] <;> norm_num

-- After two attempts `53/100` of the problems are unsolved, more than `(7/10)^2 = 49/100`; after
-- ten attempts the unsolved share is `(2^(-10) + (9/10)^10)/2`, more than `(7/10)^10`.
example :
    unsolvedShare ω₂ p₂ 2 = 53 / 100 ∧ (1 - ∑ x, ω₂ x * p₂ x) ^ 2 = 49 / 100 ∧
      unsolvedShare ω₂ p₂ 10 = ((1 / 2) ^ 10 + (9 / 10) ^ 10) / 2 ∧
      (1 - ∑ x, ω₂ x * p₂ x) ^ 10 < unsolvedShare ω₂ p₂ 10 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [unsolvedShare, ω₂, p₂, Fin.sum_univ_two]; norm_num
  · simp [ω₂, p₂, Fin.sum_univ_two]; norm_num
  · simp [unsolvedShare, ω₂, p₂, Fin.sum_univ_two]; norm_num
  · obtain ⟨-, hle, heq, -, -⟩ :=
      pow_one_sub_mean_le_unsolvedShare ω₂_nonneg ω₂_sum p₂_le 10
    refine lt_of_le_of_ne hle fun h ↦ ?_
    have := (heq (by norm_num)).1 h 0 1 (by simp [ω₂]) (by simp [ω₂])
    norm_num [p₂] at this

-- The conditional success rate after the first attempts does not increase and tends to `1/10`,
-- the success probability of the harder problem.
example : Tendsto (fun k ↦ 1 - unsolvedShare ω₂ p₂ (k + 1) / unsolvedShare ω₂ p₂ k) atTop
    (𝓝 (1 / 10)) := by
  have h := (unsolvedShare_sq_le_mul ω₂_nonneg p₂_le).2.2 1 (by simp [ω₂])
    (by simp [p₂]; norm_num) fun x _ ↦ by fin_cases x <;> norm_num [p₂]
  simpa [p₂] using h

/-! ### A problem that is never solved -/

-- With one problem never solved and one solved with probability `1/2`, the conditional success
-- rate tends to `0`.
example : Tendsto (fun k ↦ 1 - unsolvedShare ω₂ ![0, 1 / 2] (k + 1) /
    unsolvedShare ω₂ ![0, 1 / 2] k) atTop (𝓝 0) := by
  have hp : ∀ x, (![0, 1 / 2] : Fin 2 → ℝ) x ≤ 1 := fun x ↦ by
    fin_cases x <;> norm_num
  have h := (unsolvedShare_sq_le_mul ω₂_nonneg hp).2.2 0 (by simp [ω₂]) (by simp)
    fun x _ ↦ by fin_cases x <;> simp
  simpa using h

/-! ### The law with density `b θ ^ (b - 1)` -/

-- For `b = 1` the unsolved share after `k` attempts is `1/(k + 1)`.
example (k : ℕ) : ∫ θ in (0 : ℝ)..1, (1 - θ) ^ k * (1 * θ ^ ((1 : ℝ) - 1)) = 1 / (k + 1) := by
  rw [(integral_one_sub_pow_beta one_pos).1 k]
  show ∏ j ∈ range k, ((j : ℝ) + 1) / (1 + j + 1) = 1 / (k + 1)
  induction k with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ih]
    push_cast
    field_simp
    ring

-- For `b = 1/2` four times more attempts asymptotically halve the unsolved share.
example : Tendsto (fun k ↦ (∏ j ∈ range (4 * k), ((j : ℝ) + 1) / (1 / 2 + j + 1)) /
    ∏ j ∈ range k, ((j : ℝ) + 1) / (1 / 2 + j + 1)) atTop (𝓝 (1 / 2)) := by
  have h := (integral_one_sub_pow_beta (b := 1 / 2) (by norm_num)).2.2.2.1 4 (by norm_num)
  have e : ((4 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
    rw [Real.rpow_neg (by norm_num), show ((4 : ℕ) : ℝ) = 2 ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [e] at h
  exact h

end CSLibExtTest.MachineLearning.VerifiableRewards.AttemptsOnMixedProblems
