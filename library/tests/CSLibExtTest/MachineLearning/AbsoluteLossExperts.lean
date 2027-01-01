/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.AbsoluteLossExperts
import Mathlib.Tactic

/-! # Tests for prediction with expert advice under the absolute loss

* For $\beta = 1/2$ the constant is $2 \log(4/3)$, larger than $1 - \beta = 1/2$, and with the
  constant $1$ in its place the interval at $r = 1/2$ is empty.
* With two experts, one predicting $0$ and one predicting $1$ in every round, and the outcome $1$
  in every round, the forecaster that predicts the larger of $0$ and the left end of the interval
  loses at most $\log 2 / c$ over any number of rounds, for every rate $\eta > 0$.

The examples assume no hypothesis; every hypothesis of the theorems is proved. -/

namespace CSLibExtTest.MachineLearning.AbsoluteLossExperts

open _root_.Cslib.MachineLearning.AbsoluteLossExperts _root_.Cslib.MachineLearning.Hedge
open Finset Real

-- The constant for `β = 1/2`.
example : absConst (1 / 2) = 2 * log (4 / 3) := by
  norm_num [absConst]

-- It is larger than `1 - β = 1/2`.
example : 1 - 1 / 2 < absConst (1 / 2) := one_sub_lt_absConst (by norm_num) (by norm_num)

-- With the constant `1`, larger than `2 log (4/3)`, the interval at `r = 1/2` is empty.
example : ¬ 1 + log (1 / 2 + (1 - 1 / 2) / 2) / 1 ≤ -log (1 - (1 - 1 / 2) / 2) / 1 := by
  refine not_lower_le_upper (β := 1 / 2) (by norm_num) (by norm_num) ?_
  have h : log (4 / 3 : ℝ) < 4 / 3 - 1 := log_lt_sub_one_of_pos (by norm_num) (by norm_num)
  norm_num [absConst] at h ⊢
  linarith

-- The predictions of the two experts: expert `i` predicts `i`.
private def twoExperts : ℕ → Fin 2 → ℝ := fun _ i => (i : ℕ)

-- The forecaster that predicts the larger of `0` and the left end of the interval.
private noncomputable def forecast (η : ℝ) (t : ℕ) : ℝ :=
  max 0 (1 + log (exp (-η) + (1 - exp (-η)) * mean η twoExperts (fun _ => 1) t) /
    absConst (exp (-η)))

-- Its loss is at most `log 2 / c`.
example {η : ℝ} (hη : 0 < η) (T : ℕ) :
    absConst (exp (-η)) * ∑ t ∈ range T, |forecast η t - 1| ≤ log 2 := by
  have hx : ∀ t i, 0 ≤ twoExperts t i ∧ twoExperts t i ≤ 1 := by
    intro t i
    fin_cases i <;> norm_num [twoExperts]
  have hβ0 : 0 < exp (-η) := exp_pos _
  have hβ1 : exp (-η) < 1 := exp_lt_one_iff.2 (by linarith)
  have h := absConst_mul_sum_le hη hx (y := fun _ => 1) (fun _ => Or.inr rfl) (p := forecast η)
    (T := T) (fun t _ => ?_) 1
  · have h0 : expertLoss 1 (absLosses twoExperts (fun _ => 1) T) = 0 := by
      simp [expertLoss, absLosses, twoExperts]
    simpa [h0] using h
  · obtain ⟨hm0, hm1⟩ : 0 ≤ mean η twoExperts (fun _ => 1) t ∧
        mean η twoExperts (fun _ => 1) t ≤ 1 := by
      unfold mean roundLoss total
      have hw : ∀ i, 0 < weights η (absLosses twoExperts (fun _ => 1) t) (fun _ => 1) i := by
        intro i
        rw [weights_apply]
        positivity
      have hW : 0 < ∑ i, weights η (absLosses twoExperts (fun _ => 1) t) (fun _ => 1) i :=
        sum_pos (fun i _ => hw i) ⟨0, mem_univ _⟩
      refine ⟨div_nonneg (sum_nonneg fun i _ => mul_nonneg (hw i).le (hx t i).1) hW.le, ?_⟩
      rw [div_le_one hW]
      exact sum_le_sum fun i _ => by nlinarith [hw i, (hx t i).2]
    obtain ⟨hle, -⟩ := lower_le_upper hβ0 hβ1 hm0 hm1
    obtain ⟨hl1, hu0⟩ := lower_le_one_and_upper_nonneg hβ0 hβ1 hm0 hm1
    refine ⟨le_max_left _ _, max_le zero_le_one hl1, le_max_right _ _, max_le hu0 hle⟩

end CSLibExtTest.MachineLearning.AbsoluteLossExperts
