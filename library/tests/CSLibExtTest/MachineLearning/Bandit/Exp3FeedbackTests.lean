/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Bandit.Exp3Feedback

/-! Import-client tests for `CSLibExt.MachineLearning.Bandit.Exp3Feedback`. -/

namespace CSLibExtTest.Exp3Feedback

open Cslib.MachineLearning.Bandit.Adversarial

/-- Unbiasedness with probabilities `(1/4, 3/4)` and rewards `(3/4, 1/3)`, arm `0`. -/
example : ∑ a, (![1 / 4, 3 / 4] : Fin 2 → ℝ) a *
    importanceEstimate 0 ![3 / 4, 1 / 3] ![1 / 4, 3 / 4] a = 3 / 4 :=
  sum_mul_importanceEstimate (p := ![1 / 4, 3 / 4]) (x := ![3 / 4, 1 / 3]) 0 (by norm_num)

/-- Bias when an arm is never sampled: the mean estimate is `0`, not the reward `1`. -/
example : ∑ a, (![1, 0] : Fin 2 → ℝ) a * importanceEstimate 1 ![0, 1] ![1, 0] a = 0 :=
  sum_mul_importanceEstimate_of_eq_zero (p := ![1, 0]) (x := ![0, 1]) 1 (by simp)

/-- Unbiased estimates do not give an unbiased maximum: on rewards `(1/2, 1)` under uniform
sampling, the larger of the two estimates has mean `3 / 2`, while the true maximum is `1`. -/
example : ∑ a, (1 / 2 : ℝ) * max (importanceEstimate 0 ![1 / 2, 1] ![1 / 2, 1 / 2] a)
    (importanceEstimate 1 ![1 / 2, 1] ![1 / 2, 1 / 2] a) = 3 / 2 := by
  simp [importanceEstimate, Fin.sum_univ_two]
  norm_num

/-- Four arms, reward `3 / 4` on the played arm: estimate `3`. -/
example (γ : ℝ) : exp3Est γ 1 (fun _ => ((2 : Fin 4), 3 / 4)) 2 = 3 := by
  rw [exp3Est_one]; norm_num

/-- Every unplayed arm: estimate `0`. -/
example (γ : ℝ) : exp3Est γ 1 (fun _ => ((2 : Fin 4), 3 / 4)) 0 = 0 := by
  rw [exp3Est_one]; simp

/-- The estimate is not the reward. -/
example (γ : ℝ) : exp3Est γ 1 (fun _ => ((2 : Fin 4), 3 / 4)) 2 ≠ 3 / 4 := by
  rw [exp3Est_one]; norm_num

/-- The native first branch of the Exp3 bound, for every mixing parameter, is available to
clients. -/
example (T : ℕ) (γ : Set.Ioc (0 : ℝ) 1) (x : Fin T → Fin 3 → ℝ)
    (hx : ∀ t i, x t i ∈ Set.Icc (0 : ℝ) 1) :
    regret (exp3 γ) x ≤
      (Real.exp 1 - 1) * γ * Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ∑ t, x t i) +
        3 * Real.log 3 / γ := by
  simpa using (regret_exp3_le (k := 3) T).1 γ x hx

/-- Native unbiasedness of the cumulative estimates, over a whole run. -/
example (γ : Set.Ioc (0 : ℝ) 1) {T : ℕ} (x : Fin T → Fin 3 → ℝ) (j : Fin 3) :
    (actionLaw (exp3 γ) x).expect (fun a ↦ exp3Est γ T (history x a) j) = ∑ t, x t j :=
  expect_exp3Est γ x j

/-- Four arms: first-round probability `1 / 4` for the policy itself. -/
example (γ : Set.Ioc (0 : ℝ) 1) (h : Fin 0 → Fin 4 × ℝ) : (exp3 γ 0 h 3).toReal = 1 / 4 := by
  rw [exp3_zero_apply_toReal]; norm_num

/-- The tuned branch: some `γ`, depending only on `k` and `T`, attains the tuned bound. -/
example (T : ℕ) : ∃ γ : Set.Ioc (0 : ℝ) 1, ∀ x : Fin T → Fin 3 → ℝ,
    (∀ t i, x t i ∈ Set.Icc (0 : ℝ) 1) →
      regret (exp3 γ) x ≤ 2 * Real.sqrt ((Real.exp 1 - 1) * T * 3 * Real.log 3) := by
  simpa using (regret_exp3_le (k := 3) T).2

open SameFeedback in
example : ¬∃ f : (Fin 1 → Fin 2 × ℝ) → ℝ, f (history xTab playZero) = pathRegret xTab playZero ∧
    f (history yTab playZero) = pathRegret yTab playZero := not_exists_regret_of_feedback

/-- Two rounds: the tables agree on arm `0` in round one and differ everywhere else. -/
example (π : Policy 2) :
    actionLaw π ![![1 / 2, 0], ![0, 1]] ![0, 1] = actionLaw π ![![1 / 2, 1], ![1, 0]] ![0, 1] :=
  SameFeedback.actionLaw_apply_eq_of_firstReward_eq π ![![1 / 2, 0], ![0, 1]]
    ![![1 / 2, 1], ![1, 0]] 0 (by simp) ![0, 1] rfl

/-- Three arms: two tables that agree on arm `2` in round one and differ everywhere else give
every policy the same probability for the path `(2, 0)`. -/
example (π : Policy 3) :
    actionLaw π ![![0, 0, 1 / 4], ![1, 0, 0]] ![2, 0] =
      actionLaw π ![![1, 1, 1 / 4], ![0, 1, 1]] ![2, 0] :=
  SameFeedback.actionLaw_apply_eq_of_firstReward_eq π _ _ 2 (by simp) ![2, 0] rfl

/-- A client check of the recurrence `exp3Est_succ` on the one-round history `(2, 3 / 4)` with four
arms; its value `3` is checked by the `exp3Est_one` examples above. -/
example (γ : ℝ) :
    exp3Est γ 1 (fun _ => ((2 : Fin 4), 3 / 4)) 2 =
      exp3Est γ 0 (Fin.init fun _ => ((2 : Fin 4), (3 / 4 : ℝ))) 2 +
        importanceEstimate 2 (fun _ => 3 / 4) (exp3Prob γ (exp3Est γ 0 (Fin.init fun _ =>
          ((2 : Fin 4), (3 / 4 : ℝ))))) 2 :=
  exp3Est_succ γ _ 2

end CSLibExtTest.Exp3Feedback
