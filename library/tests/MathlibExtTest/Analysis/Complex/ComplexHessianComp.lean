/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.ComplexHessianComp

/-!
# Tests for the complex Hessian under a holomorphic change of variables

* For the identity map, `D` is the identity matrix and the identity is trivial.
* For a dilation `w ↦ c w`, `D = c I`, so the complex Hessian of `w ↦ r (c w)` at `z` is
  `|c|²` times that of `r` at `c z`.
-/

namespace MathlibExtTest.Analysis.Complex.ComplexHessianComp

open MetaMathlibExt Matrix Set

/-- For the identity map, the derivative matrix is the identity matrix. -/
example {n : ℕ} {r : EuclideanSpace ℂ (Fin n) → ℝ} (hr : ContDiff ℝ 2 r)
    (z : EuclideanSpace ℂ (Fin n)) :
    (complexHessian (r ∘ id) z)ᵀ = (1 : Matrix (Fin n) (Fin n) ℂ)ᴴ * (complexHessian r z)ᵀ * 1 := by
  have h := complexHessian_comp isOpen_univ isOpen_univ differentiableOn_id (mapsTo_univ _ _)
    hr.contDiffOn (mem_univ z) (hasFDerivAt_id (𝕜 := ℂ) z)
  have hD : (fun l j => (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n))
      (EuclideanSpace.single j 1)) l) = (1 : Matrix (Fin n) (Fin n) ℂ) := by
    ext l j
    simp [Matrix.one_apply, PiLp.single_apply]
  simpa only [hD, id_eq] using h

/-- For a dilation `w ↦ c w`, the complex Hessian is multiplied by `|c|²`. -/
example {n : ℕ} {r : EuclideanSpace ℂ (Fin n) → ℝ} (hr : ContDiff ℝ 2 r) (c : ℂ)
    (z : EuclideanSpace ℂ (Fin n)) :
    complexHessian (fun w => r (c • w)) z =
      ((starRingEnd ℂ) c * c) • complexHessian r (c • z) := by
  have h := complexHessian_comp isOpen_univ isOpen_univ
    (differentiableOn_id.const_smul c) (mapsTo_univ _ _) hr.contDiffOn (mem_univ z)
    ((hasFDerivAt_id (𝕜 := ℂ) z).const_smul c)
  have hD : (fun l j => ((c • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)))
      (EuclideanSpace.single j 1)) l) = c • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    ext l j
    simp [Matrix.one_apply, PiLp.single_apply]
  simp only [hD] at h
  have h2 : complexHessian (fun w => r (c • w)) z = (complexHessian (r ∘ (c • id)) z)ᵀᵀ := rfl
  rw [h2, h]
  simp only [conjTranspose_smul, conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, transpose_smul, transpose_transpose, smul_smul,
    Pi.smul_apply, id_eq, Complex.star_def]
  rw [mul_comm]

end MathlibExtTest.Analysis.Complex.ComplexHessianComp
