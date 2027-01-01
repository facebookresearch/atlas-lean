/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.RestrictedLikelihood.AverageInformationStep
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # One-component REML with one fixed effect

The first coordinate is fitted by the fixed effect while the second is a
residual observation of variance `v`. This is a model with nonempty design,
not the no-fixed-effect full likelihood. The unconstrained AI increment can
propose a negative variance even from a regular positive starting point.

Source: Zhu and Wathen, <https://arxiv.org/abs/1805.05188v1>, Eqs. (25), (34), (46), Algorithm 3.
-/

@[expose] public section

open Matrix

namespace MathlibExt.Probability.Statistics.LinearModel.AverageInformation.OneComponent

/-- Two observations, with the first coordinate fitted by the fixed effect.

Derived here as a concrete full-column-rank design.

Source: Zhu and Wathen, <https://arxiv.org/abs/1805.05188v1>, model (1), Lemma 3. -/
def design : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]

/-- A single identity covariance component.

Source: Zhu and Wathen, <https://arxiv.org/abs/1805.05188v1>, Section 4.4. -/
def component : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ => 1

/-- This variance family is exactly `v I`.

Source: Zhu and Wathen, <https://arxiv.org/abs/1805.05188v1>, Section 4.4. -/
theorem covarianceAt_eq (v : ℝ) : covarianceAt component (fun _ => v) = diagonal (fun _ => v) := by
  ext i j
  simp [covarianceAt, component, diagonal_apply, Matrix.one_apply]

private theorem design_rank : Function.Injective design.mulVec := by
  intro u w h
  ext i
  fin_cases i
  simpa [design, mulVec, dotProduct, Fin.sum_univ_succ] using congrFun h 0

private theorem component_symm (i : Fin 1) : (component i)ᵀ = component i := by
  simp [component]

private theorem covariance_pos (v : ℝ) (hv : 0 < v) :
    (covarianceAt component (fun _ => v)).PosDef := by
  rw [covarianceAt_eq]
  exact PosDef.diagonal (fun _ => hv)

private theorem diagonal_inv_of_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (h : ∀ i, d i ≠ 0) : (diagonal d)⁻¹ = diagonal (fun i => (d i)⁻¹) := by
  rw [inv_diagonal]
  congr 1
  ext i
  have hu : IsUnit d := Pi.isUnit_iff.mpr fun j => isUnit_iff_ne_zero.mpr (h j)
  simpa only [Pi.evalRingHom_apply, Ring.inverse_eq_inv] using
    hu.map_ringInverse (Pi.evalRingHom _ i)

private theorem fixed_gram (v : ℝ) (hv : v ≠ 0) :
    designᵀ * (covarianceAt component (fun _ => v))⁻¹ * design =
      diagonal (fun _ => v⁻¹) := by
  rw [covarianceAt_eq, diagonal_inv_of_ne_zero _ (fun _ => hv)]
  ext i j
  fin_cases i
  fin_cases j
  norm_num [design, Matrix.mul_apply, transpose_apply, Fin.sum_univ_succ, diagonal]

/-- The residual precision kills the fitted coordinate and keeps the
remaining coordinate with its inverse-variance weight.

Derived here by evaluating both matrix inverses in the full-design formula.

Source: Zhu and Wathen, <https://arxiv.org/abs/1805.05188v1>, Lemma 3. -/
theorem precision_eq (v : ℝ) (hv : v ≠ 0) :
    precision design (covarianceAt component (fun _ => v)) = diagonal ![0, v⁻¹] := by
  unfold precision
  rw [fixed_gram v hv, covarianceAt_eq, diagonal_inv_of_ne_zero _ (fun _ => hv),
    diagonal_inv_of_ne_zero _ (fun _ => inv_ne_zero hv)]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [design, diagonal, Matrix.mul_apply, Fin.sum_univ_succ, transpose_apply,
      Matrix.vecHead, Matrix.vecTail, vecMul, dotProduct, Function.swap, hv]

/-- The restricted likelihood is the scalar residual likelihood, with the
first coordinate removed and the parameter-independent constant omitted.

Derived here by evaluating the two log determinants and the residual quadratic.

Source: Zhu and Wathen, <https://arxiv.org/abs/1805.05188v1>, Eq. (25). -/
theorem logLikelihood_eq (v : ℝ) (hv : 0 < v) (y : Fin 2 → ℝ) :
    logLikelihood design (covarianceAt component (fun _ => v)) y =
      -(Real.log v + y 1 ^ 2 / v) / 2 := by
  unfold logLikelihood
  rw [fixed_gram v hv.ne', precision_eq v hv.ne', covarianceAt_eq]
  simp only [det_diagonal, Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, Real.log_inv,
    Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  norm_num
  rw [Real.log_mul hv.ne' hv.ne']
  ring

/-- In the one-component model, the score uses one trace degree of freedom,
and the observed and Fisher terms cancel to the half Gram entry. These
formulas distinguish the residual dimension from the number of observations.

Derived here by substituting the evaluated residual precision into the general identities.

Source: Zhu and Wathen, <https://arxiv.org/abs/1805.05188v1>, Eqs. (34), (41), (45)–(46). -/
theorem score_information_eq (v : ℝ) (hv : 0 < v) (y : Fin 2 → ℝ) (b : Fin 1 → ℝ) :
    score design component (fun _ => v) y 0 = (y 1 ^ 2 / v ^ 2 - 1 / v) / 2 ∧
    observed design component (fun _ => v) y 0 0 = y 1 ^ 2 / v ^ 3 - 1 / (2 * v ^ 2) ∧
    fisher design component (fun _ => v) b 0 0 = 1 / (2 * v ^ 2) ∧
    gramInformation design component (fun _ => v) y 0 0 = y 1 ^ 2 / (2 * v ^ 3) := by
  have hs := score_eq design component (fun _ => v) (covariance_pos v hv) design_rank y 0
  have ho := observed_eq design component (fun _ => v) (covariance_pos v hv) design_rank
    component_symm y 0 0
  have hf := fisher_eq design component (fun _ => v) (covariance_pos v hv) design_rank
    component_symm b 0 0
  dsimp only at hs ho hf
  rw [precision_eq v hv.ne'] at hs ho hf
  simp only [component, Matrix.mul_one, diagonal_mul_diagonal, trace, diag_diagonal,
    Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hs ho hf
  norm_num [Matrix.vecHead, Matrix.vecTail] at hs ho hf
  have hscore : score design component (fun _ => v) y 0 = (y 1 ^ 2 / v ^ 2 - 1 / v) / 2 := by
    rw [hs]
    ring
  have hobs : observed design component (fun _ => v) y 0 0 = y 1 ^ 2 / v ^ 3 - 1 / (2 * v ^ 2) := by
    rw [ho]
    ring
  have hfish : fisher design component (fun _ => v) b 0 0 = 1 / (2 * v ^ 2) := by
    rw [hf]
    ring
  refine ⟨hscore, hobs, hfish, ?_⟩
  rw [gramInformation_eq_average design component (fun _ => v) (covariance_pos v hv)
    design_rank component_symm y b]
  change (observed _ _ _ _ _ _ + fisher _ _ _ _ _ _) / 2 = _
  rw [hobs, hfish]
  ring

/-- A nonzero residual gives a nonsingular AI step of `2 v − v²/y₁²`.
In particular nonsingularity does not imply positive variance at the next iterate.

Derived here by solving the scalar scoring equation, using the actual REML score.

Source: Zhu and Wathen, <https://arxiv.org/abs/1805.05188v1>, Algorithm 3. -/
theorem rawStep_eq (v : ℝ) (hv : 0 < v) (y : Fin 2 → ℝ) (hy : y 1 ≠ 0) :
    rawStep? design component (fun _ => v) y = some (fun _ => 2 * v - v ^ 2 / (y 1) ^ 2) := by
  obtain ⟨hs, _, _, hg⟩ := score_information_eq v hv y 0
  have hdet : IsUnit (gramInformation design component (fun _ => v) y).det := by
    rw [det_fin_one, hg]
    exact isUnit_iff_ne_zero.mpr (div_ne_zero (pow_ne_zero 2 hy) (by positivity))
  apply (rawStep_eq_some_iff design component (fun _ => v) (covariance_pos v hv)
    design_rank component_symm y 0 hdet _).2
  rw [← gramInformation_eq_average design component (fun _ => v) (covariance_pos v hv)
    design_rank component_symm y 0]
  ext i
  fin_cases i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
    Pi.sub_apply]
  change (gramInformation design component (fun _ => v) y 0 0) *
    (2 * v - v ^ 2 / (y 1) ^ 2 - v) = score design component (fun _ => v) y 0
  rw [hg, hs]
  field_simp [hv.ne', hy]
  ring

end MathlibExt.Probability.Statistics.LinearModel.AverageInformation.OneComponent
