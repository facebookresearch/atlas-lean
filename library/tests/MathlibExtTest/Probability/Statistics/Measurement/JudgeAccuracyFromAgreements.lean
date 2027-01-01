/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.Measurement.JudgeAccuracyFromAgreements
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the accuracies of judges from their agreements

Exact values for judges who are each right with the same probability on yes items and on no items,
with verdicts independent given the truth:

* the accuracies $9/10$, $3/4$ and $5/8$ give the agreements $7/10$, $3/5$ and $9/16$, for every
  law of the truth;
* conversely, agreements $7/10$, $3/5$ and $9/16$ and accuracies at least $1/2$ force the
  accuracies $9/10$, $3/4$ and $5/8$;
* the majority of these three judges is right with probability $69/80 < 9/10$;
* a truth that is yes with probability one and the accuracies $9/10$, $3/4$, $5/8$ give the same law
  as a truth that is no with probability one and the accuracies $1/10$, $1/4$, $3/8$;
* at an even share of yes items, the pairs of accuracies $(9/10, 3/4)$ and $(1, 7/10)$ give the
  same law of the verdicts.

The examples with given accuracies take their bounds $0 \le a_j \le 1$ as hypotheses, which the
numbers satisfy; the converse example assumes accuracies in $[0, 1]$ and at least $1/2$ and the
three agreements. Every other hypothesis of the theorems is proved.
-/

namespace MathlibExtTest.Probability.Statistics.Measurement.JudgeAccuracy

open MathlibExt.Probability.Statistics.Measurement
open MathlibExt.Probability.Statistics.Measurement.JudgeAccuracy MeasureTheory
open scoped ENNReal

-- The law of a truth that is yes with probability one half.
private noncomputable def even : PMF Bool :=
  PMF.ofFintype (fun _ => (2 : ℝ≥0∞)⁻¹) (by
    rw [Fintype.sum_bool]
    exact ENNReal.inv_two_add_inv_two)

-- The square root of the square of a nonnegative rational number.
private theorem sqrt_sq_eq {x y : ℝ} (hy : 0 ≤ y) (h : x = y ^ 2) : √x = y := by
  rw [h, Real.sqrt_sq hy]

/-- For every law of the truth, judges with accuracies $9/10$, $3/4$ and $5/8$ agree with
probabilities $7/10$, $3/5$ and $9/16$. -/
example (ρ : PMF Bool) :
    let a : Fin 3 → ℝ := ![9 / 10, 3 / 4, 5 / 8]
    ∀ (ha0 : ∀ j, 0 ≤ a j) (ha1 : ∀ j, a j ≤ 1),
      (verdictLaw ρ a ha0 ha1).toMeasure.real {x | x 0 = x 1} = 7 / 10 ∧
      (verdictLaw ρ a ha0 ha1).toMeasure.real {x | x 0 = x 2} = 3 / 5 ∧
      (verdictLaw ρ a ha0 ha1).toMeasure.real {x | x 1 = x 2} = 9 / 16 := by
  intro a ha0 ha1
  have h01 := agreement_eq ρ a ha0 ha1 (j := 0) (k := 1) (by decide)
  have h02 := agreement_eq ρ a ha0 ha1 (j := 0) (k := 2) (by decide)
  have h12 := agreement_eq ρ a ha0 ha1 (j := 1) (k := 2) (by decide)
  simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h01 h02 h12
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- For every law of the truth, three judges with accuracies at least $1/2$ whose agreements are
$7/10$, $3/5$ and $9/16$ have the accuracies $9/10$, $3/4$ and $5/8$. -/
example (ρ : PMF Bool) (a : Fin 3 → ℝ) (ha0 : ∀ j, 0 ≤ a j) (ha1 : ∀ j, a j ≤ 1)
    (hhalf : ∀ j, 1 / 2 ≤ a j)
    (h01 : (verdictLaw ρ a ha0 ha1).toMeasure.real {x | x 0 = x 1} = 7 / 10)
    (h02 : (verdictLaw ρ a ha0 ha1).toMeasure.real {x | x 0 = x 2} = 3 / 5)
    (h12 : (verdictLaw ρ a ha0 ha1).toMeasure.real {x | x 1 = x 2} = 9 / 16) :
    a 0 = 9 / 10 ∧ a 1 = 3 / 4 ∧ a 2 = 5 / 8 := by
  -- No judge is at chance, since every agreement differs from one half.
  have hne : ∀ j k : Fin 3, j ≠ k →
      (verdictLaw ρ a ha0 ha1).toMeasure.real {x | x j = x k} ≠ 1 / 2 → a j ≠ 1 / 2 := by
    intro j k hjk hA hj
    have := agreement_eq ρ a ha0 ha1 hjk
    rw [hj] at this
    exact hA (by linarith)
  have h0 : a 0 ≠ 1 / 2 := hne 0 1 (by decide) (by rw [h01]; norm_num)
  have h1 : a 1 ≠ 1 / 2 := hne 1 2 (by decide) (by rw [h12]; norm_num)
  have h2 : a 2 ≠ 1 / 2 := by
    refine hne 2 1 (by decide) ?_
    rw [show {x : Fin 3 → Bool | x 2 = x 1} = {x | x 1 = x 2} by ext x; exact eq_comm, h12]
    norm_num
  have h10 : (verdictLaw ρ a ha0 ha1).toMeasure.real {x | x 1 = x 0} = 7 / 10 := by
    rw [show {x : Fin 3 → Bool | x 1 = x 0} = {x | x 0 = x 1} by ext x; exact eq_comm, h01]
  have h20 : (verdictLaw ρ a ha0 ha1).toMeasure.real {x | x 2 = x 0} = 3 / 5 := by
    rw [show {x : Fin 3 → Bool | x 2 = x 0} = {x | x 0 = x 2} by ext x; exact eq_comm, h02]
  have h21 : (verdictLaw ρ a ha0 ha1).toMeasure.real {x | x 2 = x 1} = 9 / 16 := by
    rw [show {x : Fin 3 → Bool | x 2 = x 1} = {x | x 1 = x 2} by ext x; exact eq_comm, h12]
  have e0 := (accuracy_from_agreements ρ a ha0 ha1 (j := 0) (k := 1) (l := 2) (by decide)
    (by decide) (by decide) h1 h2).2 (hhalf 0)
  have e1 := (accuracy_from_agreements ρ a ha0 ha1 (j := 1) (k := 0) (l := 2) (by decide)
    (by decide) (by decide) h0 h2).2 (hhalf 1)
  have e2 := (accuracy_from_agreements ρ a ha0 ha1 (j := 2) (k := 0) (l := 1) (by decide)
    (by decide) (by decide) h0 h1).2 (hhalf 2)
  simp only [h01, h02, h12, h10, h20, h21] at e0 e1 e2
  rw [sqrt_sq_eq (y := 4 / 5) (by norm_num) (by norm_num)] at e0
  rw [sqrt_sq_eq (y := 1 / 2) (by norm_num) (by norm_num)] at e1
  rw [sqrt_sq_eq (y := 1 / 4) (by norm_num) (by norm_num)] at e2
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- Given either truth, the majority of judges with accuracies $9/10$, $3/4$ and $5/8$ is right with
probability $69/80$, less than the accuracy $9/10$ of the first judge. -/
example (z : Bool) :
    let a : Fin 3 → ℝ := ![9 / 10, 3 / 4, 5 / 8]
    ∀ (ha0 : ∀ j, 0 ≤ a j) (ha1 : ∀ j, a j ≤ 1),
      (localIndepPMF (fun j => if z then a j else 1 - a j)
        (fun j => by split_ifs <;> linarith [ha0 j, ha1 j])
        (fun j => by split_ifs <;> linarith [ha0 j, ha1 j])).toMeasure.real
          {x | 2 ≤ Finset.card {j | x j = z}} = 69 / 80 ∧ (69 / 80 : ℝ) < 9 / 10 := by
  intro a ha0 ha1
  refine ⟨?_, by norm_num⟩
  rw [majority_of_three a ha0 ha1 z]
  simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  norm_num

/-- A truth that is yes with probability one and the accuracies $9/10$, $3/4$, $5/8$ give the same
law of the verdicts as a truth that is no with probability one and the accuracies $1/10$, $1/4$,
$3/8$. -/
example :
    let a : Fin 3 → ℝ := ![9 / 10, 3 / 4, 5 / 8]
    ∀ (ha0 : ∀ j, 0 ≤ a j) (ha1 : ∀ j, a j ≤ 1),
      verdictLaw (PMF.pure false) (fun j => 1 - a j) (fun j => by linarith [ha1 j])
        (fun j => by linarith [ha0 j]) = verdictLaw (PMF.pure true) a ha0 ha1 := by
  intro a ha0 ha1
  have h := verdictLaw_reverse (PMF.pure true) a ha0 ha1
  rwa [PMF.pure_map] at h

/-- At an even share of yes items, the pairs of accuracies $(9/10, 3/4)$ and $(1, 7/10)$ give the
same law of the verdicts of two judges. -/
example :
    let a : Fin 2 → ℝ := ![9 / 10, 3 / 4]
    let a' : Fin 2 → ℝ := ![1, 7 / 10]
    ∀ (ha0 : ∀ j, 0 ≤ a j) (ha1 : ∀ j, a j ≤ 1) (ha0' : ∀ j, 0 ≤ a' j) (ha1' : ∀ j, a' j ≤ 1),
      verdictLaw even a ha0 ha1 = verdictLaw even a' ha0' ha1' := by
  intro a a' ha0 ha1 ha0' ha1'
  refine two_judges_verdictLaw_eq _ (by simp [even]) a a' ha0 ha1 ha0' ha1' ?_
  simp only [a, a', Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

end MathlibExtTest.Probability.Statistics.Measurement.JudgeAccuracy
