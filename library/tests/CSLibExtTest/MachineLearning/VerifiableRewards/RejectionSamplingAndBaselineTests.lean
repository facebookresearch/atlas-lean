/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.VerifiableRewards.RejectionSamplingAndBaseline
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic

/-!
# Tests for rejection-sampling fine-tuning and the optimal constant baseline

The policy is the two-point logistic family on `Bool`, with probabilities `σ(θ)` on `true` and
`1 - σ(θ)` on `false` for `θ ∈ ℝ`, and the reward is `1` on `true`, so the success probability is
`p = σ(θ)` and the scores are `1 - σ(θ)` on `true` and `-σ(θ)` on `false`.

* The expected score of a successful response is `∇ log σ(θ) = 1 - σ(θ)`, at every `θ`.
* At `θ = 0`, with two draws, at least one succeeds with probability `3/4`, and the expected
  rejection-sampling update given that is `1/2`; with three draws the probability is `7/8`.
* For every baseline `b` the REINFORCE estimator has mean `σ(θ)(1 - σ(θ))`.
* The optimal constant baseline is `1 - σ(θ)`, not the expected reward `σ(θ)`, and for `θ ≠ 0` the
  baseline `σ(θ)` gives a strictly larger second moment.
-/

open Cslib.MachineLearning Cslib.MachineLearning.RejectionSamplingAndBaseline
open Real (sigmoid sigmoid_nonneg sigmoid_lt_one sigmoid_pos hasDerivAt_sigmoid sigmoid_zero
  sigmoid_inj)
open scoped Gradient

namespace CSLibExtTest.MachineLearning.VerifiableRewards.RejectionSamplingAndBaseline

private noncomputable def bern (θ : ℝ) (_ : Unit) : PMF Bool :=
  PMF.ofFintype (fun b => ENNReal.ofReal (if b then sigmoid θ else 1 - sigmoid θ)) (by
    rw [Fintype.sum_bool]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← ENNReal.ofReal_add (sigmoid_nonneg θ) (by linarith [sigmoid_lt_one θ])]
    simp)

private theorem bern_toReal (θ : ℝ) (u : Unit) (b : Bool) :
    (bern θ u b).toReal = if b then sigmoid θ else 1 - sigmoid θ := by
  rw [bern, PMF.ofFintype_apply, ENNReal.toReal_ofReal]
  split_ifs
  · exact sigmoid_nonneg θ
  · linarith [sigmoid_lt_one θ]

private theorem bern_pos (θ : ℝ) (u : Unit) (b : Bool) : 0 < bern θ u b := by
  rw [bern, PMF.ofFintype_apply, ENNReal.ofReal_pos]
  split_ifs
  · exact sigmoid_pos θ
  · linarith [sigmoid_lt_one θ]

private theorem bern_differentiableAt (θ : ℝ) (u : Unit) (b : Bool) :
    DifferentiableAt ℝ (fun θ' => (bern θ' u b).toReal) θ := by
  simp_rw [bern_toReal]
  cases b
  · exact (differentiableAt_const 1).sub (hasDerivAt_sigmoid θ).differentiableAt
  · exact (hasDerivAt_sigmoid θ).differentiableAt

private def rew (_ : Unit) (b : Bool) : ℝ := if b then 1 else 0

private theorem rew_binary (b : Bool) : rew () b = 0 ∨ rew () b = 1 := by
  cases b <;> simp [rew]

private theorem successProb (θ : ℝ) : ∑ b, (bern θ () b).toReal * rew () b = sigmoid θ := by
  simp [bern_toReal, rew]

private theorem sigmoid_ne_one (θ : ℝ) : 1 - sigmoid θ ≠ 0 := by
  linarith [sigmoid_lt_one θ]

private theorem gradient_successProb (θ : ℝ) :
    ∇ (fun θ' => ∑ b, (bern θ' () b).toReal * rew () b) θ = sigmoid θ * (1 - sigmoid θ) := by
  simp_rw [successProb]
  rw [gradient_eq_deriv', (hasDerivAt_sigmoid θ).deriv]

private theorem gradient_log_successProb (θ : ℝ) :
    ∇ (fun θ' => Real.log (∑ b, (bern θ' () b).toReal * rew () b)) θ = 1 - sigmoid θ := by
  simp_rw [successProb]
  rw [gradient_eq_deriv', ((hasDerivAt_sigmoid θ).log (sigmoid_pos θ).ne').deriv]
  field_simp [(sigmoid_pos θ).ne']

private theorem score_true (θ : ℝ) : score bern () θ true = 1 - sigmoid θ := by
  have h : (fun θ' => Real.log (bern θ' () true).toReal) = fun θ' => Real.log (sigmoid θ') := by
    funext θ'
    rw [bern_toReal]
    rfl
  rw [score, h, gradient_eq_deriv', ((hasDerivAt_sigmoid θ).log (sigmoid_pos θ).ne').deriv]
  field_simp [(sigmoid_pos θ).ne']

private theorem score_false (θ : ℝ) : score bern () θ false = -sigmoid θ := by
  have h : (fun θ' => Real.log (bern θ' () false).toReal) =
      fun θ' => Real.log (1 - sigmoid θ') := by
    funext θ'
    rw [bern_toReal]
    rfl
  have hd : HasDerivAt (fun θ' => Real.log (1 - sigmoid θ'))
      ((0 - sigmoid θ * (1 - sigmoid θ)) / (1 - sigmoid θ)) θ :=
    ((hasDerivAt_const θ (1 : ℝ)).sub (hasDerivAt_sigmoid θ)).log (sigmoid_ne_one θ)
  rw [score, h, gradient_eq_deriv', hd.deriv]
  field_simp [sigmoid_ne_one θ]
  ring

/-! ### Rejection-sampling fine-tuning -/

-- The expected score of a successful response is `∇ log σ(θ) = 1 - σ(θ)`.
example (θ : ℝ) :
    (∑ b, (bern θ () b).toReal * rew () b)⁻¹ •
        ∑ b, ((bern θ () b).toReal * rew () b) • ∇ (fun θ' => Real.log (bern θ' () b).toReal) θ =
      1 - sigmoid θ := by
  obtain ⟨h1, h2⟩ := gradient_log_expectedReward bern rew () (bern_pos θ ())
    (bern_differentiableAt θ ())
  rw [h1, h2 (by rw [successProb]; exact (sigmoid_pos θ).ne'), gradient_log_successProb]

open scoped Classical in
-- At `θ = 0` with two draws: at least one success with probability `3/4`, and the expected update
-- given that is `1/2`.
example :
    ∑ y : Fin 2 → Bool, (∏ i, (bern 0 () (y i)).toReal) *
        (if ∑ i, rew () (y i) = 0 then 0 else 1) = 3 / 4 ∧
    (∑ y : Fin 2 → Bool, (∏ i, (bern 0 () (y i)).toReal) *
        (if ∑ i, rew () (y i) = 0 then 0 else 1))⁻¹ •
      ∑ y : Fin 2 → Bool, (∏ i, (bern 0 () (y i)).toReal) •
        rejectionSamplingUpdate (fun θ x y => (bern θ x y).toReal) rew () y 0 = 1 / 2 := by
  obtain ⟨hP, -, h3⟩ := rejectionSamplingUpdate_conditionalExpectation bern rew () (K := 2)
    (by norm_num) rew_binary (bern_pos 0 ()) (bern_differentiableAt 0 ())
  rw [successProb, sigmoid_zero] at hP
  refine ⟨by rw [hP]; norm_num, ?_⟩
  rw [h3 (by rw [successProb]; exact (sigmoid_pos 0).ne'), gradient_log_successProb,
    sigmoid_zero]
  norm_num

open scoped Classical in
-- At `θ = 0` with three draws, at least one succeeds with probability `7/8`.
example :
    ∑ y : Fin 3 → Bool, (∏ i, (bern 0 () (y i)).toReal) *
        (if ∑ i, rew () (y i) = 0 then 0 else 1) = 7 / 8 := by
  obtain ⟨hP, -, -⟩ := rejectionSamplingUpdate_conditionalExpectation bern rew () (K := 3)
    (by norm_num) rew_binary (bern_pos 0 ()) (bern_differentiableAt 0 ())
  rw [hP, successProb, sigmoid_zero]
  norm_num

/-! ### The optimal constant baseline -/

-- For every baseline `b` the estimator has mean `σ(θ)(1 - σ(θ))`.
example (θ b : ℝ) :
    ∑ y, (bern θ () y).toReal • ((rew () y - b) • score bern () θ y) =
      sigmoid θ * (1 - sigmoid θ) := by
  rw [(optimalBaseline_spec bern rew () (bern_pos θ ()) (bern_differentiableAt θ ())).1 b,
    gradient_successProb]

private theorem secondMoment_score (θ : ℝ) :
    ∑ y, (bern θ () y).toReal * ‖score bern () θ y‖ ^ 2 = sigmoid θ * (1 - sigmoid θ) := by
  rw [Fintype.sum_bool, score_true, score_false, bern_toReal, bern_toReal]
  simp only [↓reduceIte, Bool.false_eq_true, Real.norm_eq_abs, sq_abs]
  ring

-- The optimal constant baseline is `1 - σ(θ)`, while the expected reward is `σ(θ)`.
example (θ : ℝ) : optimalBaseline bern rew () θ = 1 - sigmoid θ := by
  have hC := secondMoment_score θ
  rw [optimalBaseline, hC, Fintype.sum_bool, score_true, score_false, bern_toReal, bern_toReal]
  simp only [↓reduceIte, Bool.false_eq_true, rew, Real.norm_eq_abs, sq_abs]
  have h0 := (sigmoid_pos θ).ne'
  have h1 := sigmoid_ne_one θ
  field_simp
  ring

-- For `θ ≠ 0` the expected reward `σ(θ)` is a strictly worse baseline than `1 - σ(θ)`.
example (θ : ℝ) (hθ : θ ≠ 0) :
    ∑ y, (bern θ () y).toReal *
        ‖(rew () y - optimalBaseline bern rew () θ) • score bern () θ y‖ ^ 2 <
      ∑ y, (bern θ () y).toReal * ‖(rew () y - sigmoid θ) • score bern () θ y‖ ^ 2 := by
  obtain ⟨-, -, h3⟩ :=
    optimalBaseline_spec bern rew () (bern_pos θ ()) (bern_differentiableAt θ ())
  have hC : 0 < ∑ y, (bern θ () y).toReal * ‖score bern () θ y‖ ^ 2 := by
    rw [secondMoment_score]
    exact mul_pos (sigmoid_pos θ) (by linarith [sigmoid_lt_one θ])
  obtain ⟨-, hmin, -⟩ := h3 hC
  have hb : optimalBaseline bern rew () θ = 1 - sigmoid θ := by
    rw [optimalBaseline, secondMoment_score, Fintype.sum_bool, score_true, score_false,
      bern_toReal, bern_toReal]
    simp only [↓reduceIte, Bool.false_eq_true, rew, Real.norm_eq_abs, sq_abs]
    have h0 := (sigmoid_pos θ).ne'
    have h1 := sigmoid_ne_one θ
    field_simp
    ring
  have hne : sigmoid θ ≠ optimalBaseline bern rew () θ := by
    rw [hb]
    intro h
    have : sigmoid θ = sigmoid 0 := by rw [sigmoid_zero]; linarith
    exact hθ (sigmoid_inj.1 this)
  exact lt_of_le_of_ne (hmin (sigmoid θ)).1 fun h => hne ((hmin (sigmoid θ)).2.1 h.symm)

end CSLibExtTest.MachineLearning.VerifiableRewards.RejectionSamplingAndBaseline
