/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ProbabilityMassFunction.ScoreFunction
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic

/-!
# Tests for the score function

The two-point family on `Bool` with probabilities `σ(θ)` and `1 - σ(θ)`, for `θ ∈ ℝ` and the
logistic function `σ`, is positive and differentiable at every parameter. So its score has mean
zero, and the derivative of `σ` is the mean of the indicator of `true` times the score.
-/

namespace MathlibExtTest.Probability.ProbabilityMassFunction.ScoreFunction

open Real
open scoped Gradient

private noncomputable def bern (θ : ℝ) : PMF Bool :=
  PMF.ofFintype (fun b => ENNReal.ofReal (if b then sigmoid θ else 1 - sigmoid θ)) (by
    rw [Fintype.sum_bool]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← ENNReal.ofReal_add (sigmoid_nonneg θ) (by linarith [sigmoid_lt_one θ])]
    simp)

private theorem bern_toReal (θ : ℝ) (b : Bool) :
    (bern θ b).toReal = if b then sigmoid θ else 1 - sigmoid θ := by
  rw [bern, PMF.ofFintype_apply, ENNReal.toReal_ofReal]
  split_ifs
  · exact sigmoid_nonneg θ
  · linarith [sigmoid_lt_one θ]

private theorem bern_pos (θ : ℝ) (b : Bool) : 0 < bern θ b := by
  rw [bern, PMF.ofFintype_apply, ENNReal.ofReal_pos]
  split_ifs
  · exact sigmoid_pos θ
  · linarith [sigmoid_lt_one θ]

private theorem bern_differentiableAt (θ : ℝ) (b : Bool) :
    DifferentiableAt ℝ (fun θ' => (bern θ' b).toReal) θ := by
  simp_rw [bern_toReal]
  cases b
  · exact (differentiableAt_const 1).sub (hasDerivAt_sigmoid θ).differentiableAt
  · exact (hasDerivAt_sigmoid θ).differentiableAt

-- The score of the two-point family has mean zero at every parameter.
example (θ : ℝ) :
    ∑ b, (bern θ b).toReal • ∇ (fun θ' => Real.log (bern θ' b).toReal) θ = 0 :=
  PMF.sum_toReal_smul_gradient_log_eq_zero bern (bern_pos θ) (bern_differentiableAt θ)

-- The derivative of `σ`, the probability of `true`, is the mean of the indicator of `true` times
-- the score.
example (θ : ℝ) :
    ∇ sigmoid θ = ∑ b, ((bern θ b).toReal * if b then 1 else 0) •
      ∇ (fun θ' => Real.log (bern θ' b).toReal) θ := by
  rw [← PMF.gradient_sum_toReal_mul bern (fun b => if b then 1 else 0) (bern_pos θ)
    (bern_differentiableAt θ)]
  congr 1
  funext θ'
  simp [bern_toReal]

end MathlibExtTest.Probability.ProbabilityMassFunction.ScoreFunction
