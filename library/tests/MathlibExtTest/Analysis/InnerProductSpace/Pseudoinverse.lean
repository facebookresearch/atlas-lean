/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.Pseudoinverse

/-! # Tests for pseudoinverses of linear maps -/

open LinearMap EuclideanSpace

-- A rectangular map with a nontrivial kernel: the least-norm lift of a scalar has no
-- second coordinate. This works over the complex numbers without restricting to real vectors.
private noncomputable def coord : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] ℂ :=
  (PiLp.proj 2 (fun _ : Fin 2 ↦ ℂ) 0).toLinearMap

example (z : ℂ) : coord.pseudoinverse z = EuclideanSpace.single 0 z := by
  have hz : coord (EuclideanSpace.single 0 z) = z := by simp [coord]
  symm
  apply (eq_pseudoinverse_of_mem_range_iff coord ⟨_, hz⟩ _).mpr
  refine ⟨hz, fun x hx ↦ ?_⟩
  change x 0 = 0 at hx
  simp [EuclideanSpace.inner_single_right, hx]

-- With zero-dimensional domain, every datum is orthogonal to the range of the zero map.
example (z : ℝ) :
    (0 : EuclideanSpace ℝ (Fin 0) →ₗ[ℝ] ℝ).pseudoinverse z = 0 := by
  apply pseudoinverse_apply_eq_zero_of_mem_orthogonal
  simp

-- Among all vectors attaining the optimal residual, norm ties force the same vector.
example (T : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) (v w)
    (h : ‖T (T.pseudoinverse w) - w‖ = ‖T v - w‖) :
    ‖T.pseudoinverse w‖ ≤ ‖v‖ ∧ (‖T.pseudoinverse w‖ = ‖v‖ ↔ v = T.pseudoinverse w) :=
  T.pseudoinverse_minNorm w v ((T.pseudoinverse_leastSquares w v).2.mp h)

-- Compatibility with the existing rectangular real matrix inverse, in standard coordinates.
example (M : Matrix (Fin 3) (Fin 2) ℝ) :
    toMatrix (basisFun (Fin 3) ℝ).toBasis (basisFun (Fin 2) ℝ).toBasis
      M.toEuclideanLin.pseudoinverse = M.moorePenrose := by
  rw [toMatrix_pseudoinverse, Matrix.toEuclideanLin_eq_toLin_orthonormal]
  simp
