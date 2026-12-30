/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.RewardMeanSquareError
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Tests for the reward mean-square error under KL regularization

* Two answers with equal reference probabilities, the true reward `(0, 1)` and the estimate
  `(0, 1/2)`, values in `[0, 1]` and `β = 1`: the mean-square error is `1/8`, the loss is at most
  `e / 16`, and with `ε = 9/25` (so that `1 ≤ log (25/9)` and `1/8 ≤ ε²`) at most `9/50`.
* An exact estimate: the loss is at most `0`.
* Two prompts with equal probabilities: the averaged bound.
* A rare answer at `β = 1/4`: the reference gives the overrated answer probability `e^{-4}`, the
  mean-square error is `e^{-4}` and the loss is at least `1/2 - (log 2)/4 > 3/10`.

Every hypothesis of the statements is proved.
-/

open Cslib.MachineLearning.KLRegularizedReward Cslib.MachineLearning.RewardMeanSquareError

namespace CSLibExtTest.MachineLearning.RewardMeanSquareError

/-- The law with probability `1/2` on each of two answers. -/
noncomputable def half : PMF Bool :=
  PMF.ofFintype (fun _ => 2⁻¹) (by rw [Fintype.sum_bool]; exact ENNReal.inv_two_add_inv_two)

/-- The uniform reference on two answers, at every prompt. -/
noncomputable def uniformRef {X : Type*} : X → PMF Bool := fun _ => half

/-- The true reward `1` on `true` and `0` on `false`. -/
noncomputable def trueReward {X : Type*} : X × Bool → ℝ := fun p => if p.2 then 1 else 0

/-- The estimate `1/2` on `true` and `0` on `false`. -/
noncomputable def estimate {X : Type*} : X × Bool → ℝ := fun p => if p.2 then 1 / 2 else 0

/-- The reference probabilities are `1/2`. -/
theorem uniformRef_toReal {X : Type*} (x : X) (y : Bool) : (uniformRef x y).toReal = 1 / 2 := by
  simp [uniformRef, half]

/-- The rewards lie in `[0, 1]`. -/
theorem trueReward_mem {X : Type*} (x : X) (y : Bool) :
    trueReward (x, y) ∈ Set.Icc (0 : ℝ) (0 + 1) := by
  cases y <;> simp [trueReward]

/-- The estimate lies in `[0, 1]`. -/
theorem estimate_mem {X : Type*} (x : X) (y : Bool) :
    estimate (x, y) ∈ Set.Icc (0 : ℝ) (0 + 1) := by
  cases y <;> norm_num [estimate]

/-- The mean-square error of the estimate is `1/8`. -/
theorem meanSquare_estimate {X : Type*} (x : X) :
    ∑ y, (uniformRef x y).toReal * (estimate (x, y) - trueReward (x, y)) ^ 2 = 1 / 8 := by
  simp only [Fintype.sum_bool, uniformRef_toReal, estimate, trueReward]
  norm_num

/-- **Two answers.** The loss is at most `e / 16`, and, with `ε = 9/25`, at most `9/50`. -/
theorem two_answers :
    promptObjective trueReward uniformRef 1 () (optimalPolicy trueReward uniformRef 1 ()) -
        promptObjective trueReward uniformRef 1 () (optimalPolicy estimate uniformRef 1 ()) ≤
      ((Real.exp 1 / 16 : ℝ) : EReal) ∧
    promptObjective trueReward uniformRef 1 () (optimalPolicy trueReward uniformRef 1 ()) -
        promptObjective trueReward uniformRef 1 () (optimalPolicy estimate uniformRef 1 ()) ≤
      ((9 / 50 : ℝ) : EReal) := by
  obtain ⟨h1, h2⟩ := promptObjective_sub_le_meanSquare (X := Unit) trueReward estimate uniformRef
    one_pos () (a := 0) (R := 1) (fun y _ => trueReward_mem () y) (fun y _ => estimate_mem () y)
  rw [meanSquare_estimate] at h1 h2
  refine ⟨h1.trans_eq ?_, ?_⟩
  · congr 1
    norm_num
    ring
  · have hlog : (1 : ℝ) ≤ 1 * Real.log (9 / 25 : ℝ)⁻¹ := by
      rw [one_mul, Real.le_log_iff_exp_le (by norm_num)]
      have := Real.exp_one_lt_d9
      norm_num at this ⊢
      linarith
    refine (h2 (9 / 25) (by norm_num) hlog (by norm_num)).trans_eq ?_
    congr 1
    norm_num

/-- **An exact estimate.** When the estimate is the true reward, the loss is at most `0`. -/
theorem exact_estimate :
    promptObjective trueReward uniformRef 1 () (optimalPolicy trueReward uniformRef 1 ()) -
        promptObjective trueReward uniformRef 1 () (optimalPolicy trueReward uniformRef 1 ()) ≤
      ((0 : ℝ) : EReal) := by
  refine ((promptObjective_sub_le_meanSquare (X := Unit) trueReward trueReward uniformRef
    one_pos () (a := 0) (R := 1) (fun y _ => trueReward_mem () y)
    (fun y _ => trueReward_mem () y)).1).trans_eq ?_
  simp

/-- **Two prompts.** With two prompts of probability `1/2`, the loss of the objective is at most
`e / 16`. -/
theorem two_prompts :
    objective (half) trueReward uniformRef 1
        (optimalPolicy trueReward uniformRef 1) -
      objective (half) trueReward uniformRef 1
        (optimalPolicy estimate uniformRef 1) ≤ ((Real.exp 1 / 16 : ℝ) : EReal) := by
  refine ((objective_sub_le_meanSquare (half) trueReward estimate uniformRef
    one_pos (a := fun _ => 0) (R := 1) (fun x _ y _ => trueReward_mem x y)
    (fun x _ y _ => estimate_mem x y)).1).trans_eq ?_
  congr 1
  simp only [meanSquare_estimate]
  simp [half]
  ring

/-- The reference of the rare answer at `β = 1/4`: probability `e^{-4}` on `true`. -/
noncomputable def rareRef : Unit → PMF Bool := fun _ =>
  PMF.ofFintype (fun b => if b then ENNReal.ofReal (Real.exp (-1 / (1 / 4)))
    else ENNReal.ofReal (1 - Real.exp (-1 / (1 / 4)))) (by
    have h0 : 0 ≤ Real.exp (-1 / (1 / 4)) := (Real.exp_pos _).le
    have h1 : Real.exp (-1 / (1 / 4)) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
    rw [Fintype.sum_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    rw [← ENNReal.ofReal_add h0 (by linarith), add_sub_cancel, ENNReal.ofReal_one])

/-- **A rare answer at `β = 1/4`.** The loss is at least `e^4 (1/2 - (log 2)/4)` times the
mean-square error, and it is larger than `3/10`. -/
theorem rare_answer :
    (1 / 2 - 1 / 4 * Real.log 2) * Real.exp (1 / (1 / 4)) *
        ∑ y, (rareRef () y).toReal * (rareReward ((), y) - 0) ^ 2 ≤
      1 / (2 - Real.exp (-1 / (1 / 4))) - 1 / 4 * Real.log (2 - Real.exp (-1 / (1 / 4))) ∧
    3 / 10 < 1 / (2 - Real.exp (-1 / (1 / 4))) -
      1 / 4 * Real.log (2 - Real.exp (-1 / (1 / 4))) := by
  obtain ⟨hmse, -, -, hle⟩ := promptObjective_sub_rare rareRef (β := 1 / 4) (by norm_num) ()
    (by simp [rareRef])
  refine ⟨hle, ?_⟩
  rw [hmse] at hle
  have he : Real.exp (1 / (1 / 4)) * Real.exp (-1 / (1 / 4)) = 1 := by
    rw [← Real.exp_add]
    norm_num
  have hlog2 := Real.log_two_lt_d9
  have : (1 / 2 - 1 / 4 * Real.log 2) * Real.exp (1 / (1 / 4)) * Real.exp (-1 / (1 / 4)) =
      1 / 2 - 1 / 4 * Real.log 2 := by
    rw [mul_assoc, he, mul_one]
  rw [this] at hle
  norm_num at hlog2
  linarith

end CSLibExtTest.MachineLearning.RewardMeanSquareError
