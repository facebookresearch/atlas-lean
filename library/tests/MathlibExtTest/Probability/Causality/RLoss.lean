/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Causality.RLoss

/-!
# Tests for the R-loss and the R-learner objective

* The R-loss at the point masses on the treated point and on the control point.
* The R-learner objective on two units in two folds, first with constant nuisance fits, then with
  an outcome fit that sums the outcomes of each unit's training fold, which holds the other unit
  only.
* R-learner estimates: on the first two-unit example, the function equal to $4$ at the feature
  $0$ and to $0$ elsewhere is an estimate over all functions; with no units and the regularizer
  $\Lambda(\tau) = \tau(0)$ there is no estimate over all functions.
-/

@[expose] public section

open MeasureTheory MathlibExt.Probability.Causality
  MathlibExt.Probability.Causality.AugmentedIPW.CrossFitting

namespace MathlibExtTest.Probability.Causality.RLoss

/-! ### The R-loss under a point mass -/

/-- Outcome `3` for the treated point `true` and `0` for `false`. -/
def outcome : Bool → ℝ := fun b => if b then 3 else 0

/-- At the point mass on the treated point, with `m = 1`, `e = 1/2` and `τ = 2`, the R-loss is
`1`. -/
example :
    rLoss (Measure.dirac true) id {true} outcome (fun _ => 1) (fun _ => 1 / 2) (fun _ => 2) =
      1 := by
  simp [rLoss, outcome]
  norm_num

/-- At the point mass on the control point, with `m = 0`, `e = 1/4` and `τ = 4`, the R-loss is
`1`. -/
example :
    rLoss (Measure.dirac false) id {true} outcome (fun _ => 0) (fun _ => 1 / 4) (fun _ => 4) =
      1 := by
  simp [rLoss, outcome]

/-! ### The R-learner objective on two units in two folds -/

/-- Unit `0` goes to fold `0`, every other unit to fold `1`. -/
def twoFolds : ℕ → ℕ → Fin 2 := fun _ i => if i = 0 then 0 else 1

lemma trainFold_twoFolds_zero : trainFold twoFolds 2 0 = {1} := by decide

lemma trainFold_twoFolds_one : trainFold twoFolds 2 1 = {0} := by decide

/-- With constant fits `m̂ = 1` and `ê = 1/2`, the candidate `τ = 2`, no regularization,
outcomes `3` and `1` and treatments `1` and `0`, the objective is `1`. -/
example :
    rLearnerObjective twoFolds (fun i => (i : ℝ)) (fun i => if i = 0 then 3 else 1)
      (fun i => if i = 0 then 1 else 0) (fun _ _ _ _ => 1) (fun _ _ _ _ => 1 / 2)
      (fun _ _ => 0) 2 (fun _ => 2) = 1 := by
  simp [rLearnerObjective, Finset.sum_range_succ]
  norm_num

/-- With the outcome fit that sums the training outcomes of the fold, outcomes `5` and `2`,
`ê = 0`, the candidate `τ = 0` and no regularization, the objective is `9`. -/
example :
    rLearnerObjective twoFolds (fun i => (i : ℝ)) (fun i => if i = 0 then 5 else 2)
      (fun _ => 0) (fun _ _ u _ => ∑ j, (u j).2.1) (fun _ _ _ _ => 0) (fun _ _ => 0) 2
      (fun _ => 0) = 9 := by
  simp only [rLearnerObjective, Finset.sum_range_succ, Finset.sum_range_zero]
  rw [Finset.sum_coe_sort (trainFold twoFolds 2 (twoFolds 2 0))
      (fun j => if j = 0 then (5 : ℝ) else 2),
    Finset.sum_coe_sort (trainFold twoFolds 2 (twoFolds 2 1))
      (fun j => if j = 0 then (5 : ℝ) else 2),
    show twoFolds 2 0 = 0 from rfl, show twoFolds 2 1 = 1 from rfl, trainFold_twoFolds_zero,
    trainFold_twoFolds_one]
  norm_num

/-! ### R-learner estimates -/

/-- With the constant fits `m̂ = 1` and `ê = 1/2`, outcomes `3` and `1`, treatments `1` and `0`
and no regularization, the function equal to `4` at the feature `0` and to `0` elsewhere is an
R-learner estimate over all functions at sample size `2`. -/
example : IsRLearnerEstimate twoFolds (fun i => (i : ℝ)) (fun i => if i = 0 then 3 else 1)
    (fun i => if i = 0 then 1 else 0) (fun _ _ _ _ => 1) (fun _ _ _ _ => 1 / 2)
    (fun _ _ => 0) Set.univ 2 (fun t => if t = 0 then 4 else 0) := by
  refine ⟨Set.mem_univ _, fun τ _ => ?_⟩
  have h0 : rLearnerObjective twoFolds (fun i => (i : ℝ)) (fun i => if i = 0 then 3 else 1)
      (fun i => if i = 0 then 1 else 0) (fun _ _ _ _ => 1) (fun _ _ _ _ => 1 / 2)
      (fun _ _ => 0) 2 (fun t => if t = 0 then 4 else 0) = 0 := by
    simp [rLearnerObjective, Finset.sum_range_succ]
    norm_num
  rw [h0]
  simp only [rLearnerObjective, add_zero]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => sq_nonneg _)

/-- With no units and the regularizer `Λ(τ) = τ(0)`, no function is an R-learner estimate over
all functions at sample size `0`. -/
example : ¬ ∃ τHat, IsRLearnerEstimate twoFolds (fun i => (i : ℝ)) (fun _ => 0) (fun _ => 0)
    (fun _ _ _ _ => 0) (fun _ _ _ _ => 0) (fun _ τ => τ 0) Set.univ 0 τHat := by
  rintro ⟨τHat, -, h⟩
  have h1 := h (fun t => τHat t - 1) (Set.mem_univ _)
  simp only [rLearnerObjective, Finset.range_zero, Finset.sum_empty, mul_zero, zero_add] at h1
  linarith

end MathlibExtTest.Probability.Causality.RLoss
