/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.VerifiableRewards.DynamicSampling
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic

/-!
# Tests for dynamic sampling

* The filter keeps a group with rewards `1, 0` and drops a group with rewards `1, 1`.
* On three responses with equal rewards both directions are `0`.
* Two prompts, one policy: the two-point logistic family on `Bool`, with probabilities `σ(θ)` and
  `1 - σ(θ)`, at `θ = 0`. At the first prompt the reward is `1` on `true` only, so `p = 1/2`:
  - with two draws a group is kept with probability `1/2`, and given that it is kept the
    leave-one-out direction has mean `1/2` and the group-relative direction `1/4`, where
    `∇J(0) = σ'(0) = 1/4`;
  - with three draws a group is kept with probability `3/4`.

  At the second prompt every response has reward `1`, the boundary case `p = 1`: every group is
  dropped, and both conditional expectations are `0` by the convention `t / 0 = 0`.
-/

open Cslib.MachineLearning Cslib.MachineLearning.DynamicSampling
open Cslib.MachineLearning.GroupRelativeReinforce Cslib.MachineLearning.LeaveOneOutBaseline
open Real (sigmoid sigmoid_nonneg sigmoid_lt_one sigmoid_pos hasDerivAt_sigmoid deriv_sigmoid
  sigmoid_zero)
open scoped Gradient

namespace CSLibExtTest.MachineLearning.VerifiableRewards.DynamicSampling

private def win (_ : Unit) (b : Bool) : ℝ := if b then 1 else 0

-- The filter keeps a group whose rewards differ and drops a group of equal rewards.
example : dynamicSamplingFilter win () ![true, false] = 1 ∧
    dynamicSamplingFilter win () ![true, true] = 0 := by
  constructor
  · unfold dynamicSamplingFilter
    split_ifs with h
    · have := h 0 1
      simp [win] at this
    · rfl
  · unfold dynamicSamplingFilter
    split_ifs with h
    · rfl
    · exact absurd (fun i j => by fin_cases i <;> fin_cases j <;> simp [win]) h

-- On three responses with equal rewards both directions are `0`.
example {E X Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [Fintype Y] (π : E → X → Y → ℝ) (r : X → Y → ℝ) (x : X) (y : Fin 3 → Y) (θₜ : E)
    (h : ∀ i j, r x (y i) = r x (y j)) :
    direction π r x y θₜ = 0 ∧ leaveOneOutDirection π r x y θₜ = 0 := by
  obtain ⟨h0, -⟩ := dynamicSamplingFilter_smul_direction (Y := Y) π r x θₜ
  exact ⟨(h0 y h).1, (h0 y h).2 (by norm_num)⟩

/-! ### Two prompts and the logistic family -/

private noncomputable def bern (θ : ℝ) (_ : Bool) : PMF Bool :=
  PMF.ofFintype (fun b => ENNReal.ofReal (if b then sigmoid θ else 1 - sigmoid θ)) (by
    rw [Fintype.sum_bool]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← ENNReal.ofReal_add (sigmoid_nonneg θ) (by linarith [sigmoid_lt_one θ])]
    simp)

private theorem bern_toReal (θ : ℝ) (x b : Bool) :
    (bern θ x b).toReal = if b then sigmoid θ else 1 - sigmoid θ := by
  rw [bern, PMF.ofFintype_apply, ENNReal.toReal_ofReal]
  split_ifs
  · exact sigmoid_nonneg θ
  · linarith [sigmoid_lt_one θ]

private theorem bern_pos (θ : ℝ) (x b : Bool) : 0 < bern θ x b := by
  rw [bern, PMF.ofFintype_apply, ENNReal.ofReal_pos]
  split_ifs
  · exact sigmoid_pos θ
  · linarith [sigmoid_lt_one θ]

private theorem bern_differentiableAt (θ : ℝ) (x b : Bool) :
    DifferentiableAt ℝ (fun θ' => (bern θ' x b).toReal) θ := by
  simp_rw [bern_toReal]
  cases b
  · exact (differentiableAt_const 1).sub (hasDerivAt_sigmoid θ).differentiableAt
  · exact (hasDerivAt_sigmoid θ).differentiableAt

-- At the first prompt (`true`) the reward is `1` on `true` only; at the second it is always `1`.
private def rew (x b : Bool) : ℝ := if x then (if b then 1 else 0) else 1

private theorem rew_binary (x b : Bool) : rew x b = 0 ∨ rew x b = 1 := by
  cases x <;> cases b <;> simp [rew]

private theorem successProb_true (θ : ℝ) :
    ∑ b, (bern θ true b).toReal * rew true b = sigmoid θ := by
  simp [bern_toReal, rew]

private theorem successProb_false (θ : ℝ) : ∑ b, (bern θ false b).toReal * rew false b = 1 := by
  simp [bern_toReal, rew]

private theorem gradient_successProb_true :
    ∇ (fun θ => ∑ b, (bern θ true b).toReal * rew true b) 0 = 1 / 4 := by
  simp_rw [successProb_true]
  rw [gradient_eq_deriv', deriv_sigmoid]
  simp only [sigmoid_zero]
  norm_num

-- First prompt, two draws: a group is kept with probability `1/2`; given that, the
-- leave-one-out direction has mean `1/2` and the group-relative direction `1/4`.
example :
    ∑ y : Fin 2 → Bool, (∏ i, (bern 0 true (y i)).toReal) * dynamicSamplingFilter rew true y =
        1 / 2 ∧
    (∑ y : Fin 2 → Bool, (∏ i, (bern 0 true (y i)).toReal) * dynamicSamplingFilter rew true y)⁻¹ •
        ∑ y : Fin 2 → Bool, (∏ i, (bern 0 true (y i)).toReal) •
          (dynamicSamplingFilter rew true y •
            leaveOneOutDirection (fun θ x y => (bern θ x y).toReal) rew true y 0) = 1 / 2 ∧
    (∑ y : Fin 2 → Bool, (∏ i, (bern 0 true (y i)).toReal) * dynamicSamplingFilter rew true y)⁻¹ •
        ∑ y : Fin 2 → Bool, (∏ i, (bern 0 true (y i)).toReal) •
          (dynamicSamplingFilter rew true y •
            direction (fun θ x y => (bern θ x y).toReal) rew true y 0) = 1 / 4 := by
  obtain ⟨-, hkeep, hdir, hloo⟩ := conditionalExpectation_dynamicSampling bern rew true 0
    (K := 2) le_rfl (rew_binary true) (bern_pos 0 true) (bern_differentiableAt 0 true)
  rw [successProb_true, sigmoid_zero] at hkeep
  rw [successProb_true, sigmoid_zero, gradient_successProb_true] at hdir hloo
  refine ⟨by rw [hkeep]; norm_num, by rw [hloo]; norm_num, by rw [hdir]; norm_num⟩

-- First prompt, three draws: a group is kept with probability `3/4`.
example :
    ∑ y : Fin 3 → Bool, (∏ i, (bern 0 true (y i)).toReal) * dynamicSamplingFilter rew true y =
      3 / 4 := by
  obtain ⟨-, hkeep, -, -⟩ := conditionalExpectation_dynamicSampling bern rew true 0
    (K := 3) (by norm_num) (rew_binary true) (bern_pos 0 true) (bern_differentiableAt 0 true)
  rw [hkeep, successProb_true, sigmoid_zero]
  norm_num

-- Second prompt, the boundary `p = 1`: every group is dropped, so the keep probability is `0`
-- and both conditional expectations are `0`.
example (θ : ℝ) :
    ∑ y : Fin 2 → Bool, (∏ i, (bern θ false (y i)).toReal) * dynamicSamplingFilter rew false y =
        0 ∧
    (∑ y : Fin 2 → Bool, (∏ i, (bern θ false (y i)).toReal) *
        dynamicSamplingFilter rew false y)⁻¹ •
        ∑ y : Fin 2 → Bool, (∏ i, (bern θ false (y i)).toReal) •
          (dynamicSamplingFilter rew false y •
            leaveOneOutDirection (fun θ x y => (bern θ x y).toReal) rew false y θ) = 0 := by
  obtain ⟨-, hkeep, -, hloo⟩ := conditionalExpectation_dynamicSampling bern rew false θ
    (K := 2) le_rfl (rew_binary false) (bern_pos θ false) (bern_differentiableAt θ false)
  have h0 : (1 : ℝ) - 1 ^ 2 - (1 - 1) ^ 2 = 0 := by norm_num
  rw [successProb_false, h0] at hkeep hloo
  rw [inv_zero, zero_smul] at hloo
  exact ⟨hkeep, hloo⟩

end CSLibExtTest.MachineLearning.VerifiableRewards.DynamicSampling
