/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.SeveralVariables.HolomorphicRealJacobian
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.LinearAlgebra.Complex.Determinant
import Mathlib.LinearAlgebra.Determinant

/-! Tests for `MathlibExt.SeveralComplexVariables.det_jacobianMatrix_realCoords_eq_norm_sq`.

* The real coordinates of a point $z$ of $\mathbb{C}^1$ are the real and imaginary parts of $z_1$.
* For the identity map of $\mathbb{C}^n$, $\det B = 1$.
* For $z \mapsto a z$ on $\mathbb{C}^n$, $\det B = |a|^{2n}$.
* Complex conjugation on $\mathbb{C}^1$ is real-linear but not holomorphic, and its real Jacobian
  determinant is $-1$, which is not a squared modulus: the identity needs holomorphy. -/

open Complex MathlibExt.SeveralComplexVariables

namespace MathlibExtTest.Analysis.Complex.SeveralVariables.HolomorphicRealJacobian

-- The real coordinates of a point of `ℂ¹` are the real and imaginary parts of its entry.
example (z : Fin 1 → ℂ) : realCoords 1 z 0 = (z 0).re ∧ realCoords 1 z 1 = (z 0).im :=
  ⟨by simpa using realCoords_apply_two_mul z 0, by simpa using realCoords_apply_two_mul_add_one z 0⟩

-- For the identity map, `det B = 1`.
example (n : ℕ) (p : Fin n → ℂ) :
    (MetaMathlibExt.jacobianMatrix (fun x => realCoords n (id ((realCoords n).symm x)))
      (realCoords n p)).det = 1 := by
  rw [det_jacobianMatrix_realCoords_eq_norm_sq (isOpen_univ.mem_nhds (Set.mem_univ p))
    differentiableOn_id]
  have h : (Matrix.of fun j k => fderiv ℂ (id : (Fin n → ℂ) → (Fin n → ℂ)) p (Pi.single k 1) j) =
      1 := by
    ext j k
    simp [Matrix.one_apply, Pi.single_apply]
  rw [h, Matrix.det_one, norm_one, one_pow]

-- For `z ↦ a • z`, `det B = ‖a‖ ^ (2 * n)`.
example (n : ℕ) (a : ℂ) (p : Fin n → ℂ) :
    (MetaMathlibExt.jacobianMatrix (fun x => realCoords n (a • (realCoords n).symm x))
      (realCoords n p)).det = ‖a‖ ^ (2 * n) := by
  have hf : (fun z : Fin n → ℂ => a • z) = ⇑(a • ContinuousLinearMap.id ℂ (Fin n → ℂ)) := by
    ext z; simp
  rw [det_jacobianMatrix_realCoords_eq_norm_sq (f := fun z : Fin n → ℂ => a • z)
    (isOpen_univ.mem_nhds (Set.mem_univ p))
    (by rw [hf]; exact (ContinuousLinearMap.differentiable _).differentiableOn)]
  have h : (Matrix.of fun j k => fderiv ℂ (fun z : Fin n → ℂ => a • z) p (Pi.single k 1) j) =
      Matrix.diagonal fun _ => a := by
    rw [hf, ContinuousLinearMap.fderiv]
    ext j k
    simp [Matrix.diagonal_apply, Pi.single_apply]
  rw [h, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_pow,
    ← pow_mul, mul_comm]

-- Complex conjugation on `ℂ¹` is not holomorphic, and its real Jacobian determinant is `-1`.
example : (MetaMathlibExt.jacobianMatrix
    (fun x => realCoords 1 (fun k => (starRingEnd ℂ) ((realCoords 1).symm x k))) 0).det = -1 := by
  set c := realCoords 1
  let L : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) :=
    ContinuousLinearMap.pi fun k => conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.proj k)
  have hF : (fun x => c (fun k => (starRingEnd ℂ) (c.symm x k))) =
      ⇑((c : (Fin 1 → ℂ) →L[ℝ] (Fin (1 * 2) → ℝ)).comp
        (L.comp (c.symm : (Fin (1 * 2) → ℝ) →L[ℝ] (Fin 1 → ℂ)))) := by
    ext x i
    simp [L]
  rw [hF, MetaMathlibExt.jacobianMatrix_eq_toMatrix'_fderiv _ _
    (ContinuousLinearMap.differentiableAt _), ContinuousLinearMap.fderiv, LinearMap.det_toMatrix']
  have h1 : (((c : (Fin 1 → ℂ) →L[ℝ] (Fin (1 * 2) → ℝ)).comp
      (L.comp (c.symm : (Fin (1 * 2) → ℝ) →L[ℝ] (Fin 1 → ℂ)))) :
        (Fin (1 * 2) → ℝ) →ₗ[ℝ] (Fin (1 * 2) → ℝ)) =
      ((c : (Fin 1 → ℂ) ≃ₗ[ℝ] (Fin (1 * 2) → ℝ)) : (Fin 1 → ℂ) →ₗ[ℝ] (Fin (1 * 2) → ℝ)) ∘ₗ
        (L : (Fin 1 → ℂ) →ₗ[ℝ] (Fin 1 → ℂ)) ∘ₗ
        (((c : (Fin 1 → ℂ) ≃ₗ[ℝ] (Fin (1 * 2) → ℝ)).symm) :
          (Fin (1 * 2) → ℝ) →ₗ[ℝ] (Fin 1 → ℂ)) := by
    ext x
    rfl
  rw [h1, LinearMap.det_conj]
  let e : ℂ ≃ₗ[ℝ] (Fin 1 → ℂ) := (LinearEquiv.funUnique (Fin 1) ℝ ℂ).symm
  have h2 : (L : (Fin 1 → ℂ) →ₗ[ℝ] (Fin 1 → ℂ)) =
      (e : ℂ →ₗ[ℝ] (Fin 1 → ℂ)) ∘ₗ conjAe.toLinearEquiv.toLinearMap ∘ₗ
        (e.symm : (Fin 1 → ℂ) →ₗ[ℝ] ℂ) := by
    ext k z j
    fin_cases k
    fin_cases j
    simp [L, e]
  rw [h2, LinearMap.det_conj, Complex.det_conjAe]

end MathlibExtTest.Analysis.Complex.SeveralVariables.HolomorphicRealJacobian
