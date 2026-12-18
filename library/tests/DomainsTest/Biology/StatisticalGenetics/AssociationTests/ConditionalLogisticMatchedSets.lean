/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.AssociationTests.ConditionalLogisticMatchedSets
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for matched-set conditional case probabilities
-/

open WantedExt.Biology.StatisticalGenetics.ConditionalLogisticMatchedSetsWanted

private def pairExposures (i : Fin 2) (_ : Fin 1) : ℝ := i.val

-- The exposures 0 and 1 are both shifted by 3, with a nonzero coefficient.
example (α : ℝ) :
    conditionalCaseProb (M := 1) α (fun _ => Real.log 2) (fun i => pairExposures i + fun _ => 3) 0 =
      conditionalCaseProb (M := 1) α (fun _ => Real.log 2) pairExposures 0 :=
  conditionalCaseProb_add_const α (fun _ => Real.log 2) pairExposures (fun _ => 3) 0

-- At coefficient log 2, the two unshifted weights are 1 and 2, regardless of the intercept.
example (α : ℝ) :
    conditionalCaseProb (M := 1) α (fun _ => Real.log 2) pairExposures 0 = 1 / 3 := by
  rw [conditionalCaseProb_eq, Fin.sum_univ_two]
  simp [dotProduct, pairExposures, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

-- For discordant counts (2, 1), evaluate the pair probabilities at the proposed maximizer.
private theorem sigmoid_log_two : Real.sigmoid (Real.log 2) = 2 / 3 := by
  rw [Real.sigmoid_def, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

private theorem sigmoid_neg_log_two : Real.sigmoid (-Real.log 2) = 1 / 3 := by
  rw [Real.sigmoid_neg, sigmoid_log_two]
  norm_num

private theorem fitted_pair_probs :
    Real.sigmoid (-Real.log 2 + 2 * Real.log 2) * (1 - Real.sigmoid (-Real.log 2)) = 4 / 9 ∧
      Real.sigmoid (-Real.log 2) * (1 - Real.sigmoid (-Real.log 2 + 2 * Real.log 2)) = 1 / 9 := by
  rw [show -Real.log 2 + 2 * Real.log 2 = Real.log 2 by ring,
    sigmoid_log_two, sigmoid_neg_log_two]
  norm_num

-- Compute the public likelihood at zero and at the fit, independently of the maximizer theorem.
example : perPairInterceptLogLik (fun _ : Fin 2 => 0) (fun _ : Fin 1 => 0) 0 <
    perPairInterceptLogLik (fun _ : Fin 2 => -Real.log 2) (fun _ : Fin 1 => -Real.log 2)
      (2 * Real.log 2) := by
  calc
    _ = Real.log (1 / 64) := by
      rw [perPairInterceptLogLik_const]
      norm_num [Real.sigmoid_zero]
      rw [two_mul, ← Real.log_mul (x := 1 / 4) (y := 1 / 4) (by norm_num) (by norm_num),
        ← Real.log_mul (x := 1 / 4 * (1 / 4)) (y := 1 / 4) (by norm_num) (by norm_num)]
      norm_num
    _ < Real.log (16 / 729) := Real.log_lt_log (by norm_num) (by norm_num)
    _ = _ := by
      rw [perPairInterceptLogLik_const, fitted_pair_probs.1, fitted_pair_probs.2]
      norm_num
      rw [two_mul, ← Real.log_mul (x := 4 / 9) (y := 4 / 9) (by norm_num) (by norm_num),
        ← Real.log_mul (x := 4 / 9 * (4 / 9)) (y := 1 / 9) (by norm_num) (by norm_num)]
      norm_num

-- At zero slope, displacing an intercept from zero strictly decreases that pair's probability.
example : Real.sigmoid (Real.log 2) * (1 - Real.sigmoid (Real.log 2)) = 2 / 9 ∧
    Real.sigmoid (Real.log 2) * (1 - Real.sigmoid (Real.log 2)) <
      Real.sigmoid 0 * (1 - Real.sigmoid 0) := by
  rw [sigmoid_log_two, Real.sigmoid_zero]
  norm_num

example : Real.exp (2 * Real.log 2) = (2 : ℝ) ^ 2 := by
  rw [two_mul, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2), pow_two]

-- Client example: the two exposed-case pairs may have different intercepts.
example : perPairInterceptLogLik ![0, Real.log 2] (fun _ : Fin 1 => 0) 0 ≤
    perPairInterceptLogLik (fun _ : Fin 2 => -Real.log 2) (fun _ : Fin 1 => -Real.log 2)
      (2 * Real.log 2) := by
  simpa using perPairInterceptLogLik_le (n₁₀ := 2) (n₀₁ := 1) (by decide) (by decide)
    ![0, Real.log 2] (fun _ => 0) 0

private def controlCount : Fin 3 → ℕ := Fin.cases 1 (Fin.cases 2 fun _ => 0)

private noncomputable def matchedExposure (s : Fin 3) (j : Fin (controlCount s + 1))
    (_ : Fin 1) : ℝ :=
  Real.log ((Fin.cases (motive := fun s => Fin (controlCount s + 1) → ℝ)
    ![2, 8] (Fin.cases ![6, 3, 9] (fun _ _ => 7)) s) j)

-- Independently evaluate both formulas at β = 1. The three sets have respectively
-- one, two and zero controls, with case and control weights (2, 8), (6, 3, 9) and (7).
example :
    (∏ s, Real.exp ((fun _ => (1 : ℝ)) ⬝ᵥ matchedExposure s 0) /
      ∑ j, Real.exp ((fun _ => (1 : ℝ)) ⬝ᵥ matchedExposure s j)) = 1 / 15 ∧
    (∏ s, 1 / (1 + ∑ j : Fin (controlCount s),
      Real.exp ((fun _ => (1 : ℝ)) ⬝ᵥ (matchedExposure s j.succ - matchedExposure s 0)))) =
      1 / 15 := by
  constructor
  · rw [Fin.prod_univ_succ (n := 2), Fin.prod_univ_succ (n := 1), Fin.prod_univ_one]
    simp only [dotProduct, Fin.sum_univ_one, one_mul]
    change (Real.exp (Real.log 2) / ∑ j : Fin 2, Real.exp (Real.log (![2, 8] j))) *
      ((Real.exp (Real.log 6) / ∑ j : Fin 3, Real.exp (Real.log (![6, 3, 9] j))) *
      (Real.exp (Real.log 7) / ∑ _ : Fin 1, Real.exp (Real.log 7))) = _
    norm_num [Fin.sum_univ_one, Fin.sum_univ_two, Fin.sum_univ_three, Real.exp_log]
  · rw [Fin.prod_univ_succ (n := 2), Fin.prod_univ_succ (n := 1), Fin.prod_univ_one]
    simp only [dotProduct_sub, Real.exp_sub]
    simp only [dotProduct, Fin.sum_univ_one, one_mul]
    change (1 / (1 + ∑ j : Fin 1, Real.exp (Real.log (![2, 8] j.succ)) / Real.exp (Real.log 2))) *
      ((1 / (1 + ∑ j : Fin 2, Real.exp (Real.log (![6, 3, 9] j.succ)) / Real.exp (Real.log 6))) *
      (1 / (1 + ∑ _ : Fin 0, Real.exp (Real.log 7) / Real.exp (Real.log 7)))) = _
    norm_num [Fin.sum_univ_zero, Fin.sum_univ_one, Fin.sum_univ_two, Real.exp_log]

-- Client example: a case with no controls has the same likelihood in both forms.
example :
    (∏ _ : Fin 1, Real.exp ((fun _ : Fin 1 => (1 : ℝ)) ⬝ᵥ (fun _ => Real.log 7)) /
      ∑ _ : Fin 1, Real.exp ((fun _ : Fin 1 => (1 : ℝ)) ⬝ᵥ (fun _ => Real.log 7))) =
      ∏ _ : Fin 1, 1 / (1 + ∑ _ : Fin 0, Real.exp 0) := by
  simpa only [sub_self, dotProduct_zero] using
    prod_conditionalLikelihood_eq (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 1)
      (fun _ _ _ => Real.log 7)

-- For discordant counts (2, 1), evaluate the conditional log-likelihood at slope 0 and at
-- slope log 2, independently of the maximizer theorem.
example : pairedConditionalLogLik 2 1 0 < pairedConditionalLogLik 2 1 (Real.log 2) := by
  calc
    _ = Real.log ((1 / 2) ^ 3) := by
      rw [pairedConditionalLogLik, Real.exp_zero, Real.log_pow]
      norm_num
      ring
    _ < Real.log ((2 / 3) ^ 2 * (1 / 3)) := Real.log_lt_log (by norm_num) (by norm_num)
    _ = _ := by
      rw [pairedConditionalLogLik, Real.exp_log (by norm_num : (0 : ℝ) < 2),
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      norm_num

-- Client example: for discordant counts (2, 1) the maximizer is log 2, so slope 0 scores
-- strictly lower.
example : pairedConditionalLogLik 2 1 0 < pairedConditionalLogLik 2 1 (Real.log 2) := by
  have h := pairedConditionalLogLik_max (n₁₀ := 2) (n₀₁ := 1) (by decide) (by decide) 0
  rw [show ((2 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = 2 by norm_num] at h
  exact lt_of_le_of_ne h.1 fun heq => (Real.log_pos one_lt_two).ne (h.2.mp heq)
