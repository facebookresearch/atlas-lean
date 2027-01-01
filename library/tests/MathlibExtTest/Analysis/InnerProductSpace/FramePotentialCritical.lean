/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.FramePotentialCritical
import MathlibExt.Analysis.InnerProductSpace.FramePotentialLowerBound
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Matrix MathlibExt.Analysis.InnerProductSpace.FiniteFrame
open scoped Matrix.Norms.Frobenius InnerProductSpace

namespace FramePotentialCriticalTest

-- The Frobenius Gram objective agrees with the existing real frame-potential lower bound.
example {d n : ℕ} (hd : 0 < d) (Z : Matrix (Fin d) (Fin n) ℝ) :
    (∑ j, ‖(WithLp.toLp 2 (Z.col j) : EuclideanSpace ℝ (Fin d))‖ ^ 2) ^ 2 ≤ d * ‖Zᵀ * Z‖ ^ 2 := by
  clear hd
  have h := EuclideanSpace.sq_sum_norm_sq_le_mul_sum_inner_sq d n
    (fun j ↦ WithLp.toLp 2 (Z.col j))
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  · simpa [Real.rpow_two, Real.norm_eq_abs, sq_abs, inner_matrix_col_col, Matrix.col] using h
  · positivity

private abbrev M := Matrix (Fin 2) (Fin 2) ℂ
private abbrev colV (Z : M) (j : Fin 2) : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (Z.col j)
private def stationary : M := !![1, Complex.I; 0, 0]
private noncomputable def oblique : M := !![1, (3/5 : ℂ); 0, (⟨0, 4/5⟩ : ℂ)]
private def perturbation : M := !![Complex.I, 0; Complex.I, 0]

-- A rank-one pair of unit columns is stationary even though it does not span the plane.
example : ∀ H : M, (∀ j, (⟪colV stationary j, colV H j⟫_ℂ).re = 0) →
    fderiv ℝ (fun Z : M ↦ ‖Zᴴ * Z‖ ^ 2) stationary H = 0 := by
  have hu (j : Fin 2) : ‖colV stationary j‖ = 1 := by
    have hs : ‖colV stationary j‖ ^ 2 = 1 := by
      fin_cases j <;> norm_num [EuclideanSpace.norm_sq_eq, colV, stationary, Matrix.col,
        Fin.sum_univ_two]
    nlinarith [norm_nonneg (colV stationary j)]
  apply (framePotential_critical_iff stationary hu).mpr; intro j
  refine ⟨2, Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
  · ext k; fin_cases j <;> fin_cases k <;>
      norm_num [toEuclideanLin, toLpLin_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, mul_apply,
        conjTranspose_apply, stationary, Matrix.col, Fin.sum_univ_two]
  · intro hz; simpa [hz] using hu j

-- The first column perturbation has inner product i with its column: real-tangent, not
-- complex-orthogonal. Its derivative is nonzero, so these two oblique columns are not critical.
example : (∀ j, ‖colV oblique j‖ = 1) ∧ (∀ j, (⟪colV oblique j, colV perturbation j⟫_ℂ).re = 0) ∧
    fderiv ℝ (fun Z : M ↦ ‖Zᴴ * Z‖ ^ 2) oblique perturbation = 48/25 := by
  constructor
  · intro j
    have hs : ‖colV oblique j‖ ^ 2 = 1 := by
      fin_cases j <;> norm_num [EuclideanSpace.norm_sq_eq, colV, oblique, Matrix.col,
        Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply, Complex.div_re, Complex.div_im]
    nlinarith [norm_nonneg (colV oblique j)]
  constructor
  · intro j; fin_cases j <;> norm_num [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      colV, oblique, perturbation, Matrix.col, Fin.sum_univ_two]
  · rw [framePotential_fderiv_apply]
    norm_num [toEuclideanLin, toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Matrix.mulVec, Matrix.vecMul, mul_apply, conjTranspose_apply, Matrix.col,
      oblique, perturbation,
      Fin.sum_univ_two, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im,
      Complex.normSq_apply, Complex.star_def]

end FramePotentialCriticalTest
