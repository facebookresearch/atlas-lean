/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.EigenRotation
import Mathlib.LinearAlgebra.Matrix.Notation

/-! # Tests for eigen-rotation with a singular training kernel -/

open Matrix MeasureTheory ProbabilityTheory WithLp
open MathlibExt.Biology.StatisticalGenetics.MixedModel
open WantedExt.Biology.EigenRotationWanted

namespace DomainsTest.Biology.StatisticalGenetics.EigenRotation

private abbrev U : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
private abbrev K : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![4, 0]
private abbrev Q := U * diagonal (fun _ : Fin 1 => (2 : ℝ))

private theorem kernelPSD : K.PosSemidef :=
  PosSemidef.diagonal (fun i => by fin_cases i <;> norm_num)

private theorem orthonormalColumn : Uᵀ * U = 1 := by
  ext i j
  fin_cases i
  fin_cases j
  norm_num [U, Matrix.mul_apply, Fin.sum_univ_two]

private theorem kernelDecomposition : K = U * diagonal (fun _ => (2 : ℝ) ^ 2) * Uᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [K, U, Matrix.mul_apply, diagonal_apply]

private noncomputable abbrev law (u : ℝ) :=
  (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)).prod
    (multivariateGaussian 0 (u • (1 : Matrix (Fin 2) (Fin 2) ℝ)))

-- Even with no residual variance, the retained direction has variance four and the omitted
-- direction has variance zero; no inverse of the training kernel is available.
example :
    let g := fun ω : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) => toEuclideanLin Q ω.1
    Var[fun ω => (g ω).ofLp 0; law 0] = 4 ∧ Var[fun ω => (g ω).ofLp 1; law 0] = 0 := by
  intro g
  have h := eigenRotation (law 0) K kernelPSD U (fun _ => 2) orthonormalColumn
    (by norm_num) kernelDecomposition 1 0 3 (by norm_num) (by norm_num) Prod.fst Prod.snd
    measurable_fst measurable_snd (indepFun_prod measurable_id measurable_id)
    (by simp [law]) (by simp [law]) (1 : Matrix (Fin 2) (Fin 2) ℝ)
  obtain ⟨_, _, _, _, _, cov, _⟩ := h
  have hm (i : Fin 2) : Measurable (fun ω => (g ω).ofLp i) :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).measurable.comp
      ((MetaMathlibExt.continuous_toEuclideanLin Q).measurable.comp measurable_fst)
  have variance (i : Fin 2) : Var[fun ω => (g ω).ofLp i; law 0] = K i i := by
    rw [← covariance_self (hm i).aemeasurable]
    exact (cov i i).trans (one_mul _)
  rw [variance, variance]
  norm_num [K]

-- At unit variances and intercept three the fitted reduced effect is 2(8−3)/(4+1) = 2,
-- independently of the response in the omitted direction.
example (x : ℝ) :
    let v := toLp 2 ![8, x]
    let mean := toLp 2 (fun _ : Fin 2 => (3 : ℝ))
    (toEuclideanLin (Qᵀ * (phenCov Q 1 1)⁻¹) (v - mean)).ofLp 0 = 2 := by
  intro v mean
  have h := eigenRotation (law 1) K kernelPSD U (fun _ => 2) orthonormalColumn
    (by norm_num) kernelDecomposition 1 1 3 (by norm_num) (by norm_num) Prod.fst Prod.snd
    measurable_fst measurable_snd (indepFun_prod measurable_id measurable_id)
    (by simp [law]) (by simp [law]) (1 : Matrix (Fin 2) (Fin 2) ℝ)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, solver, _⟩ := h
  obtain ⟨_, _, _, _, gain⟩ := solver (by norm_num) (by norm_num) v
  have hi := congrFun gain 0
  simp only [one_smul, Matrix.one_mul] at hi
  rw [← hi]
  norm_num [v, mean, Q, U, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two, Matrix.mul_apply]

end DomainsTest.Biology.StatisticalGenetics.EigenRotation
