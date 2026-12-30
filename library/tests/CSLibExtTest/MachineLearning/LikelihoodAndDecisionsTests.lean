/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.LikelihoodAndDecisions
import Mathlib.Tactic

/-!
# Tests for likelihood and decisions

* `three_outcomes`: two actions and three outcomes with the values `0, 1/2, 1`; a model that
  prefers the second action, while the truth prefers the first, loses `1/2`, at most twice its
  largest error `1/2` on the values.
* `example_tenth`: the example of the third theorem with `δ = 1/10` and equal weights: the
  criterion of the first model is `(1/5) log (3/2)`, at most `1/10`, that of the second is `log 2`;
  the first model chooses the worst action, with the loss `1/5`; the second model has exact values.
* `example_tenth_bound`: for `δ = 1/10`, every hypothesis of the second theorem holds for the truth
  and the first model, so the loss `1/5` of its choice is at most twice the square root of half its
  divergence.
-/

open Finset Real MathlibExt.Probability.FiniteProbability Cslib.MachineLearning.Variational
open Cslib.MachineLearning.LikelihoodAndDecisions

namespace CSLibExtTest.MachineLearning.LikelihoodAndDecisions

/-! ### Choosing with a model -/

-- The truth and a model on three outcomes, for two actions.
noncomputable def truth3 : Bool → Fin 3 → ℝ :=
  fun a => if a then ![0, 1 / 2, 1 / 2] else ![1 / 2, 1 / 2, 0]

noncomputable def model3 : Bool → Fin 3 → ℝ :=
  fun a => if a then ![1 / 2, 1 / 2, 0] else ![1 / 4, 1 / 2, 1 / 4]

noncomputable def values3 : Fin 3 → ℝ := ![0, 1 / 2, 1]

theorem three_outcomes :
    expectation (truth3 true) values3 - expectation (truth3 false) values3 = 1 / 2 ∧
      (∀ a, expectation (model3 a) values3 ≤ expectation (model3 false) values3) ∧
      valueError truth3 model3 values3 = 1 / 2 ∧
      expectation (truth3 true) values3 - expectation (truth3 false) values3 ≤
        2 * valueError truth3 model3 values3 := by
  have hv : ∀ a, expectation (model3 a) values3 = if a then 1 / 4 else 1 / 2 := by
    intro a
    cases a <;> simp [expectation, model3, values3, Fin.sum_univ_three] <;> norm_num
  have ht : ∀ a, expectation (truth3 a) values3 = if a then 3 / 4 else 1 / 4 := by
    intro a
    cases a <;> simp [expectation, truth3, values3, Fin.sum_univ_three] <;> norm_num
  have hb : ∀ a, expectation (model3 a) values3 ≤ expectation (model3 false) values3 := by
    intro a
    rw [hv, hv]
    cases a <;> norm_num
  have he : valueError truth3 model3 values3 = 1 / 2 := by
    rw [valueError]
    apply le_antisymm
    · refine sup'_le _ _ fun a _ => ?_
      rw [hv, ht]
      cases a <;> norm_num [abs_of_nonneg, abs_of_nonpos]
    · refine le_trans ?_ (le_sup' (fun a => |expectation (model3 a) values3 -
        expectation (truth3 a) values3|) (mem_univ true))
      rw [hv, ht]
      norm_num [abs_of_nonpos]
  refine ⟨by rw [ht, ht]; norm_num, hb, he, ?_⟩
  exact decision_loss_le_value_error truth3 model3 values3 hb true

/-! ### The example with `δ = 1/10` -/

theorem example_tenth :
    criterion (fun _ => 1 / 2) (truth (1 / 10)) (swappedModel (1 / 10)) = 1 / 5 * log (3 / 2) ∧
      criterion (fun _ => 1 / 2) (truth (1 / 10)) (swappedModel (1 / 10)) ≤ 1 / 10 ∧
      criterion (fun _ => 1 / 2) (truth (1 / 10)) (coinModel (1 / 10)) = log 2 ∧
      (∀ b, (∀ a, expectation (swappedModel (1 / 10) a) success ≤
        expectation (swappedModel (1 / 10) b) success) → b = false) ∧
      expectation (truth (1 / 10) true) success - expectation (truth (1 / 10) false) success =
        1 / 5 ∧
      valueError (truth (1 / 10)) (coinModel (1 / 10)) success = 0 := by
  obtain ⟨h1, h2, -, -, h5, h6, h7, -, h9⟩ := likely_model_worst_action (δ := 1 / 10)
    (μ := fun _ => 1 / 2) (by norm_num) (by norm_num) (fun _ => by norm_num)
    (by simp)
  refine ⟨?_, ?_, h2, h5, ?_, h7⟩
  · rw [h1]
    norm_num
  · refine h9.trans ?_
    norm_num
  · rw [h6]
    norm_num

theorem example_tenth_bound :
    expectation (truth (1 / 10) true) success - expectation (truth (1 / 10) false) success ≤
      2 * univ.sup' univ_nonempty fun c =>
        √(kl (truth (1 / 10) c) (swappedModel (1 / 10) c) / 2) := by
  have hT : ∀ a x, 0 ≤ truth (1 / 10) a x := by
    intro a x
    cases a <;> rcases x with ⟨_ | _, _ | _⟩ <;> norm_num [truth, bern, successProb]
  have hS : ∀ a x, 0 ≤ swappedModel (1 / 10) a x := by
    intro a x
    cases a <;> rcases x with ⟨_ | _, _ | _⟩ <;> norm_num [swappedModel, bern, successProb]
  have hT1 : ∀ a, ∑ x, truth (1 / 10) a x = 1 := by
    intro a
    cases a <;> simp [truth, bern, Fintype.sum_prod_type]
  have hS1 : ∀ a, ∑ x, swappedModel (1 / 10) a x = 1 := by
    intro a
    cases a <;> simp [swappedModel, bern, Fintype.sum_prod_type]
  have hsupp : ∀ a x, swappedModel (1 / 10) a x = 0 → truth (1 / 10) a x = 0 := by
    intro a x hx
    rcases x with ⟨_ | _, b⟩
    · simp [truth]
    · cases a <;> cases b <;> norm_num [swappedModel, bern, successProb] at hx
  have hV : ∀ x, 0 ≤ success x ∧ success x ≤ 1 := by
    rintro ⟨_, _ | _⟩ <;> norm_num [success]
  have hmax : ∀ a, expectation (swappedModel (1 / 10) a) success ≤
      expectation (swappedModel (1 / 10) false) success := by
    intro a
    simp [expectation, swappedModel, success, bern, successProb, Fintype.sum_prod_type]
    cases a <;> norm_num
  exact (decision_loss_le_sqrt_kl hT hT1 hS hS1 hsupp hV).2 false hmax true

end CSLibExtTest.MachineLearning.LikelihoodAndDecisions
