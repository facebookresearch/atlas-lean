/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.OptimalStopping.LastSuccess
import Mathlib.Tactic

/-! # Tests of the odds rule and its competitors -/

noncomputable section
open MeasureTheory ProbabilityTheory ProbabilityTheory.LastSuccess Finset
open scoped NNReal
namespace MathlibExtTest.Probability.LastSuccess

private abbrev odds : List ℝ≥0 := [3, 2, 1 / 2]

-- If the first trial succeeded, skip the second one; if it failed, accept a second-trial success.
private def adaptive (h : List Bool) (b : Bool) : Bool :=
  b && (decide (h = [false]) || decide (2 ≤ h.length))

private lemma cut : threshold odds = 1 := by
  norm_num [threshold, odds]
  norm_num [show (1 : ℝ≥0) ≤ 5 / 2 by rw [le_div_iff₀ (by norm_num)]; norm_num, show ¬(1 : ℝ≥0) ≤ 1 / 2 by norm_num]

example : threshold odds = 1 ∧ threshold ([2, 0, 1] : List ℝ≥0) = 2 ∧
    threshold ([0, 1 / 4, 1 / 3] : List ℝ≥0) = 0 := by
  rw [cut]; norm_num [threshold]

example : winProb odds (firstSuccess (threshold odds)) = 5 / 9 := by
  rw [winProb_threshold_eq, cut]; norm_num [odds, List.drop_succ_cons]

example (rule : List Bool → Bool → Bool) : winProb odds rule ≤ 5 / 9 := by
  calc
    _ ≤ _ := winProb_le_threshold odds rule
    _ = _ := by rw [winProb_threshold_eq, cut]; norm_num [odds, List.drop_succ_cons]

example : winProb [0, 1 / 4, 1 / 3] (firstSuccess (threshold [0, 1 / 4, 1 / 3])) = 7 / 20 := by
  rw [winProb_threshold_eq]
  norm_num [threshold]
  norm_num [show ¬(1 : ℝ≥0) ≤ 7 / 12 by norm_num]

-- Enumerate the product atoms independently of the odds formula and compare three rules.
private lemma eight (f : (Fin 3 → Bool) → ℝ) :
    ∑ w, f w = ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, f ![a,b,c] := by
  rw [← (Fin.consEquiv (fun _ : Fin 3 ↦ Bool)).sum_comp f, Fintype.sum_prod_type]
  apply sum_congr rfl; intro a _
  rw [← (finTwoArrowEquiv Bool).symm.sum_comp, Fintype.sum_prod_type]; rfl

private lemma expand (rule : List Bool → Bool → Bool) : winProb odds rule =
    ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, if wins rule [a,b,c] then
      (if a then (3 : ℝ) / 4 else 1 / 4) * (if b then 2 / 3 else 1 / 3) *
        (if c then 1 / 3 else 2 / 3) else 0 := by
  classical
  let E := (univ : Finset (Fin 3 → Bool)).filter fun w ↦ wins rule (List.ofFn w) = true
  have hE : {w : Fin 3 → Bool | wins rule (List.ofFn w) = true} = ↑E := by ext; simp [E]
  unfold winProb; simp only [odds, List.length_cons, List.length_nil] at *; rw [hE, ← sum_measureReal_singleton]; unfold E; rw [sum_filter, eight]
  apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _; apply sum_congr rfl; intro c _
  have hlist : List.ofFn (![a,b,c] : Fin 3 → Bool) = [a,b,c] := by simp [List.ofFn_succ]
  simp only [hlist]; split
  · rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]; simp_rw [← measureReal_def]
    cases a <;> cases b <;> cases c <;>
      norm_num [Fin.prod_univ_succ, odds, bernoulliMeasure_real_apply]
  · rfl

example : winProb odds adaptive = 7 / 18 ∧ winProb odds (firstSuccess 0) = 11 / 36 ∧
    winProb odds (firstSuccess 1) = 5 / 9 := by
  norm_num [expand, Fintype.sum_bool, wins, adaptive, firstSuccess]

end MathlibExtTest.Probability.LastSuccess
