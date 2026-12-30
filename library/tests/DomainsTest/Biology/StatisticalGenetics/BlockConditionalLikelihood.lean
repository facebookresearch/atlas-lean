/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.BlockConditionalLikelihood
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests of marginal scores and the orthogonal-block counterexample -/

open Domains.Biology.StatisticalGenetics.BlockConditionalLikelihood Matrix

-- A nonsymmetric design distinguishes the normalized transpose from the design itself.
example : blockScore !![(1 : ℝ), 1; -1, 1] ![3, 1] = ![1, 2] := by
  ext i
  fin_cases i <;> norm_num [blockScore, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

-- Even for perfectly collinear markers the score is defined, with no LD inverse.
example : blockScore !![(1 : ℝ), -1; -1, 1] ![2, -2] = ![2, -2] := by
  ext i
  fin_cases i <;> norm_num [blockScore, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

-- In this realization the off-block effect is negative; it cancels in the first score.
example : let w := ![true, true, true, false]
    let y := OrthogonalBlocks.design w *ᵥ OrthogonalBlocks.effects w
    y 0 = -(1 / 5 : ℝ) ∧ blockScore (OrthogonalBlocks.design w) y 0 = 3 / 5 := by
  constructor
  · norm_num [OrthogonalBlocks.design, OrthogonalBlocks.effects, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ]
  · exact ((OrthogonalBlocks.conditional_variance_counterexample.2.2.2.2.1 _).2.2.2.2).trans (by
      norm_num [OrthogonalBlocks.effects])

namespace CenteredBlockTest

open MeasureTheory ProbabilityTheory MathlibExt.Biology.StatisticalGenetics.LDScore

local notation "fairWeight" => (⟨1 / 2, by constructor <;> norm_num⟩ : Set.Icc (0 : ℝ) 1)
local notation "coin" => bernoulliMeasure true false fairWeight

-- X and v are centered unit-variance columns, with Xᵀv = 2. The residual is ±v.
private noncomputable def X : Matrix (Fin 4) (Fin 1) ℝ :=
  Matrix.of fun k _ => ![√2, -√2, 0, 0] k

private noncomputable def v : Fin 4 → ℝ := ![√2, 0, -√2, 0]
private noncomputable def R (b : Bool) : Fin 4 → ℝ := cond b v (-v)
private noncomputable def Z : Bool → (Fin 4 → Fin 1 → ℝ) × (Fin 1 → ℝ) := fun _ => (X, 0)

-- The conditioning variables are constant, so the conditional law is the fair law on ±v.
private theorem residualLaw (b : Bool) :
    condDistrib R Z coin (Z b) = bernoulliMeasure v (-v) fairWeight := by
  have h := condDistrib_comp_map (μ := coin) (X := Z) (Y := R)
    measurable_const.aemeasurable (measurable_of_finite _).aemeasurable
  have hz : Measure.map Z coin = Measure.dirac (Z b) := by simp [Z]
  rw [hz] at h
  change (Measure.dirac (Z b)).bind (condDistrib R Z coin) = Measure.map R coin at h
  rwa [Measure.dirac_bind (Kernel.measurable _) _, map_bernoulliMeasure] at h

-- At H = 0 the score has conditional second moment 1/4 even though the residual is
-- sample-centered in each realization and coordinate three has variance zero, not one.
example : IsStandardized X ∧ (∀ b, (∑ k, R b k) = 0 ∧ (∑ k, R b k ^ 2) = 4 ∧ R b 3 = 0) ∧
    coin[fun b => blockScore X (R b) 0 ^ 2 | ⊥] =ᵐ[coin] fun _ => (1 / 4 : ℝ) := by
  have hX : IsStandardized X := by
    intro j
    norm_num [X, Fin.sum_univ_succ, Real.sq_sqrt]
  refine ⟨hX, ?_, ?_⟩
  · intro b
    cases b <;> norm_num [R, v, Fin.sum_univ_succ, Real.sq_sqrt]
  · let Q := bernoulliMeasure v (-v) fairWeight
    have h0 (k : Fin 4) : (∫ r, r k ∂Q) = 0 := by
      rw [integral_bernoulliMeasure]; simp; ring
    have hC (k l : Fin 4) : cov[fun r => r k, fun r => r l; Q] = v k * v l := by
      simp only [covariance, h0, sub_zero, Q, integral_bernoulliMeasure, Pi.neg_apply,
        smul_eq_mul, neg_mul_neg]; ring
    have model := block_conditional_moments coin Z measurable_const R
      (measurable_of_finite _).aemeasurable 0 (Filter.Eventually.of_forall fun b => ?_)
      (fun _ => Integrable.of_finite) (fun _ _ => Integrable.of_finite)
    · have hd := hX.ldCorr_self (by decide) 0
      have hof : Matrix.of (fun i j => X i j) = X := rfl
      have hz : ((ldCorr X : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ (0 : Fin 1 → ℝ)) 0 = 0 :=
        congrFun (Matrix.mulVec_zero (Matrix.of (ldCorr X))) 0
      simpa [Z, hof, hd, hz, sq] using model.2 0 0
    · dsimp only
      rw [residualLaw]
      refine ⟨fun k => (memLp_two_iff_integrable_sq (measurable_pi_apply k).aestronglyMeasurable).2
        (integrable_bernoulliMeasure _ _ _ _), h0, ?_⟩
      change Xᵀ * (Matrix.of (fun k l => cov[fun r => r k, fun r => r l; Q]) * X) =
        (1 - 0 : ℝ) • (Xᵀ * X)
      ext i j
      norm_num [Matrix.mul_apply, Function.swap, hC, X, v, Fin.sum_univ_succ,
        Real.mul_self_sqrt]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

end CenteredBlockTest
