/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Classification.LogitAdjustment
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

/-!
# Tests for logit adjustment

Two inputs, false for $u$ and true for $v$, and two classes, false for the common class and true
for the rare one, with $p(v, \mathrm{rare}) = 9/1000$, $p(v, \mathrm{common}) = 11/1000$,
$p(u, \mathrm{rare}) = 1/1000$ and $p(u, \mathrm{common}) = 979/1000$, so that the priors are
$99/100$ and $1/100$:

* the classifier that predicts the common class everywhere, which is the most likely class at both
  inputs, has accuracy $99/100$ and balanced error $1/2$;
* the classifier that predicts the rare class at $v$ only has accuracy $247/250$ and balanced error
  $1/18$, the least balanced error;
* the scores $\log p(y \mid x) - \log \pi_y$ minimize the adjusted loss with $\tau = 1$ and are
  largest at the rare class at $v$ and at the common class at $u$.

The hypotheses of the theorems are proved for these examples: the set of classes is nonempty, the
law is positive and the class priors are positive.
-/

namespace Cslib.MachineLearning.LogitAdjustment

open Finset Real

-- The joint law of the example.
private noncomputable def law : Bool → Bool → ℝ
  | true, true => 9 / 1000
  | true, false => 11 / 1000
  | false, true => 1 / 1000
  | false, false => 979 / 1000

private lemma law_pos (x y : Bool) : 0 < law x y := by
  cases x <;> cases y <;> norm_num [law]

private lemma prior_true : prior law true = 1 / 100 := by
  simp [prior, law]
  norm_num

private lemma prior_false : prior law false = 99 / 100 := by
  simp [prior, law]
  norm_num

private lemma prior_pos (y : Bool) : 0 < prior law y := by
  cases y <;> simp only [prior_true, prior_false] <;> norm_num

-- The classifier that predicts the common class everywhere.
private def common (_ : Bool) : Bool := false

-- The classifier that predicts the rare class at `v` only.
private def adjusted (x : Bool) : Bool := x

example : ∑ x, law x (common x) = 99 / 100 ∧ balancedError law common = 1 / 2 ∧
    (∀ x y, law x y ≤ law x (common x)) := by
  refine ⟨?_, ?_, fun x y => ?_⟩
  · simp [law, common]
    norm_num
  · simp [balancedError, law, common, prior_true, prior_false]
    norm_num
  · cases x <;> cases y <;> norm_num [law, common]

example : ∑ x, law x (adjusted x) = 247 / 250 ∧ balancedError law adjusted = 1 / 18 ∧
    ∀ h' : Bool → Bool, balancedError law adjusted ≤ balancedError law h' := by
  refine ⟨?_, ?_, (balancedError_le_iff law prior_pos adjusted).2 fun x y => ?_⟩
  · simp [law, adjusted]
    norm_num
  · simp [balancedError, law, adjusted, prior_true, prior_false]
    norm_num
  · cases x <;> cases y <;> norm_num [law, adjusted, prior_true, prior_false]

example : (∀ g, adjustedLoss law 1
      (fun x y => log (law x y / ∑ c, law x c) - 1 * log (prior law y)) ≤ adjustedLoss law 1 g) ∧
    ∀ x y, log (law x y / ∑ c, law x c) - 1 * log (prior law y) ≤
      log (law x (adjusted x) / ∑ c, law x c) - 1 * log (prior law (adjusted x)) := by
  refine ⟨(adjustedLoss_minimizer law law_pos 1).1, fun x y => ?_⟩
  have hP : 0 < ∑ c, law x c := sum_pos (fun c _ => law_pos x c) univ_nonempty
  rw [one_mul, one_mul, ← log_div (div_pos (law_pos x y) hP).ne' (prior_pos y).ne',
    ← log_div (div_pos (law_pos x (adjusted x)) hP).ne' (prior_pos _).ne']
  refine log_le_log (div_pos (div_pos (law_pos x y) hP) (prior_pos y)) ?_
  rw [div_div, div_div, mul_comm (∑ c, law x c), mul_comm (∑ c, law x c), ← div_div, ← div_div]
  refine div_le_div_of_nonneg_right ?_ hP.le
  cases x <;> cases y <;> norm_num [law, adjusted, prior_true, prior_false]

end Cslib.MachineLearning.LogitAdjustment
