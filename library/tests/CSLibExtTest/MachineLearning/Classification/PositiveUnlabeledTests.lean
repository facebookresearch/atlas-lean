/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Classification.PositiveUnlabeled
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.NormNum

/-!
# Tests for positive and unlabeled data

* Two inputs and the labelling frequency $c = 3/10$: an input positive for sure, of weight $1/2$,
  and an input positive with probability $1/2$, of weight $1/2$. The probability of a label is
  $3/10$ at the first input and $3/20$ at the second, so it is below $1/2$ at both, although the
  first input is positive for sure.
* The point masses at true for the positives and at false for the negatives, the prior $2/5$
  and the 0–1 losses of the identity classifier: both sides of the risk identity are $0$.
* Two labelled points $0, 1$ and three unlabeled points $2, 3, 4$ of $\mathbb{N}$, the prior $2/5$
  and the classifier positive below $2$: the empirical risk of its 0–1 loss is $-2/5$, the
  clipped estimate is $0$, and the bounds hold.

The hypotheses of the theorems are proved for these examples: no negative is labelled, the
labelled positives weigh $c = 3/10 \ge 0$ times the positives, and the weights are nonnegative; the
prior $2/5$ lies in $[0, 1]$ and the loss against the negative class is integrable for both point
masses; the losses lie in $[0, 1]$, there are $2 \ge 1$ labelled points, and the classifier is
positive at the labelled points and negative at the unlabeled ones.
-/

namespace Cslib.MachineLearning.PositiveUnlabeled

open Finset MeasureTheory

/-! ### The finite model -/

-- Weights of input, class and label for `c = 3/10`.
private noncomputable def wts : Bool → Bool → Bool → ℝ
  | true, true, true => 3 / 20
  | true, true, false => 7 / 20
  | true, false, _ => 0
  | false, true, true => 3 / 40
  | false, true, false => 7 / 40
  | false, false, true => 0
  | false, false, false => 1 / 4

example : labelPosterior wts true = 3 / 10 ∧ classPosterior wts true = 1 ∧
    labelPosterior wts false = 3 / 20 ∧ classPosterior wts false = 1 / 2 ∧
    ∀ x, labelPosterior wts x < 1 / 2 := by
  have hneg : ∀ x, wts x false true = 0 := fun x => by cases x <;> rfl
  have hscar : ∀ x, wts x true true = 3 / 10 * (wts x true true + wts x true false) := fun x => by
    cases x <;> norm_num [wts]
  refine ⟨?_, ?_, ?_, ?_, fun x => ?_⟩
  · norm_num [labelPosterior, wts]
  · norm_num [classPosterior, wts]
  · norm_num [labelPosterior, wts]
  · norm_num [classPosterior, wts]
  · have h := (labelPosterior_eq wts hneg hscar x).2
      (fun y s => by cases x <;> cases y <;> cases s <;> norm_num [wts]) (by norm_num)
    linarith

/-! ### The risk identity -/

example : (2 / 5 : ℝ) * ∫ x, (if x then (0 : ℝ) else 1) ∂Measure.dirac true +
      ∫ x, (if x then (1 : ℝ) else 0)
        ∂(ENNReal.ofReal (2 / 5) • Measure.dirac true +
          ENNReal.ofReal (1 - 2 / 5) • Measure.dirac false) -
      2 / 5 * ∫ x, (if x then (1 : ℝ) else 0) ∂Measure.dirac true =
    2 / 5 * ∫ x, (if x then (0 : ℝ) else 1) ∂Measure.dirac true +
      (1 - 2 / 5) * ∫ x, (if x then (1 : ℝ) else 0) ∂Measure.dirac false := by
  exact unbiased_risk (Measure.dirac true) (Measure.dirac false) (by norm_num) (by norm_num) _ _
    (Integrable.of_finite) (Integrable.of_finite)

example : (2 / 5 : ℝ) * ∫ x, (if x then (0 : ℝ) else 1) ∂Measure.dirac true +
      (1 - 2 / 5) * ∫ x, (if x then (1 : ℝ) else 0) ∂Measure.dirac false = 0 := by
  simp

/-! ### The empirical risks -/

-- The labelled points `0` and `1`.
private def labelled : Fin 2 → ℕ := ![0, 1]

-- The unlabeled points `2`, `3` and `4`.
private def unlabeled : Fin 3 → ℕ := ![2, 3, 4]

-- The classifier positive below `2`.
private def below2 (x : ℕ) : Bool := decide (x < 2)

example : puRisk (2 / 5) (fun x => if below2 x then 0 else 1) (fun x => if below2 x then 1 else 0)
      labelled unlabeled = -(2 / 5) ∧
    nnPuRisk (2 / 5) (fun x => if below2 x then 0 else 1) (fun x => if below2 x then 1 else 0)
      labelled unlabeled = 0 := by
  refine puRisk_reaches_neg (by norm_num) (by norm_num) labelled unlabeled below2 (fun k => ?_)
    (fun l => ?_)
  · fin_cases k <;> rfl
  · fin_cases l <;> rfl

example : -(2 / 5) ≤ puRisk (2 / 5) (fun x => if below2 x then 0 else 1)
      (fun x => if below2 x then 1 else 0) labelled unlabeled ∧
    0 ≤ nnPuRisk (2 / 5) (fun x => if below2 x then 0 else 1)
      (fun x => if below2 x then 1 else 0) labelled unlabeled := by
  obtain ⟨h1, h2, -⟩ := puRisk_bounds (π := 2 / 5) (by norm_num)
    (fun x => if below2 x then 0 else 1) (fun x => if below2 x then 1 else 0)
    (fun x => by split_ifs <;> norm_num) (fun x => by split_ifs <;> norm_num) labelled unlabeled
  exact ⟨h1, h2⟩

end Cslib.MachineLearning.PositiveUnlabeled
