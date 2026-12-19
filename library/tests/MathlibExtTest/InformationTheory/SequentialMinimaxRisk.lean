/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SequentialMinimaxRisk

open InformationTheory.SequentialPrediction Finset
open scoped ENNReal

-- The unknown bit is perfectly revealed by each observation. Before observing anything a
-- fair random guess balances the two parameters; after seeing one bit the loss can be zero.
private noncomputable def row (θ : Bool) : PMF Bool := PMF.pure θ
private def err (_θ a z : Bool) : ℝ≥0∞ := if a = z then 0 else 1

private theorem pure_avg {α : Type*} (a : α) (f : α → ℝ≥0∞) : (PMF.pure a).expectENN f = f a := by
  classical
  simp [PMF.expectENN, PMF.pure_apply, ite_mul]

private theorem err_avg (r : PMF Bool) (θ : Bool) :
    (r.expectENN fun a ↦ (row θ).expectENN (err θ a)) = r (!θ) := by
  simp only [row, PMF.expectENN_eq_sum, Fintype.sum_bool]
  cases θ <;> simp [err]

private theorem risk_first (q : (Fin 0 → Bool) → PMF Bool) (θ : Bool) :
    iidPredictionRisk row err q θ = q (fun _ ↦ false) (!θ) := by
  rw [iidPredictionRisk]
  simp only [err_avg]
  have h (w : Fin 0 → Bool) : q w (!θ) = q (fun _ ↦ false) (!θ) := by
    rw [Subsingleton.elim w (fun _ ↦ false)]
  simp_rw [h, PMF.expectENN_const]

private theorem firstRisk : individualRisk row err 1 = (2 : ℝ≥0∞)⁻¹ := by
  apply le_antisymm
  · refine iInf_le_of_le (fun _ ↦ PMF.uniformFintype Bool) (iSup_le fun θ ↦ ?_)
    simp [risk_first, PMF.uniformFintype_apply]
  · apply le_iInf
    intro q
    let r := q (fun _ ↦ false)
    have h : r true + r false = 1 := by simpa only [tsum_fintype, Fintype.sum_bool] using r.tsum_coe
    have he : (2 : ℝ≥0∞)⁻¹ + 2⁻¹ = 1 := by rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by finiteness)]
    by_contra! hl
    have h₀ := (le_iSup (fun θ ↦ iidPredictionRisk row err q θ) false).trans_lt hl
    have h₁ := (le_iSup (fun θ ↦ iidPredictionRisk row err q θ) true).trans_lt hl
    rw [risk_first] at h₀ h₁
    have contra : r true + r false < (2 : ℝ≥0∞)⁻¹ + 2⁻¹ := ENNReal.add_lt_add h₀ h₁
    rw [h, he] at contra
    exact (lt_irrefl _) contra

private theorem secondRisk : individualRisk row err 2 = 0 := by
  apply le_antisymm _ (by positivity)
  refine iInf_le_of_le (fun w ↦ PMF.pure (w (0 : Fin 1))) (iSup_le fun θ ↦ ?_)
  rw [iidPredictionRisk, PMF.expectENN_eq_sum]
  simp only [PMF.iidTuple_apply, row, pure_avg]
  apply le_of_eq
  apply sum_eq_zero
  intro w _
  by_cases h : w 0 = θ <;> simp [PMF.pure_apply, h, err]

-- The first guess costs one half in the worst case; observing the bit makes stage two free.
example : cumulativeRisk row err 2 = (2 : ℝ≥0∞)⁻¹ := by
  apply le_antisymm
  · have h := minimax_prediction_chain row err 1
    exact (h.2.1.trans h.2.2).trans_eq (by simp [sum_range_succ, firstRisk, secondRisk])
  · rw [← firstRisk]
    apply le_iInf
    intro q
    refine (iInf_le (fun p ↦ ⨆ θ, iidPredictionRisk row err p θ) (q 0)).trans ?_
    refine iSup_mono fun θ ↦ ?_
    exact single_le_sum (f := fun i : Fin 2 ↦ iidPredictionRisk row err (q i) θ)
      (fun _ _ ↦ bot_le) (mem_univ (0 : Fin 2))

-- A non-constant strategy: use the opposite action at the first and second stages. The
-- random-time predictor must really mix these actions, not use only the final stage.
example (w : Fin 1 → Bool) :
    randomTimeRule (n := 1) (A := Bool) (fun i _ ↦ PMF.pure (decide (i = 0))) w true = (2 : ℝ≥0∞)⁻¹ := by
  simp [randomTimeRule, PMF.bind_apply, tsum_fintype, PMF.pure_apply,
    PMF.uniformFintype_apply]
