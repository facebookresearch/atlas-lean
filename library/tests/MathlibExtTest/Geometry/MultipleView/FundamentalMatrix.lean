/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.MultipleView.FundamentalMatrix
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Tests for the fundamental matrix of two projective cameras

The camera `[I | 0]` has rank `3` and centre `(0, 0, 0, 1)`, while the zero matrix is not a camera.
The cross-product matrix multiplies as the cross product and is skew-symmetric. The epipole of
`[I | t]` with respect to the centre `(0, 0, 0, 1)` is `t`. For `P = [I | 0]` and `P' = [I | t]` the
pseudoinverse of `P` is `[I; 0]` and the fundamental matrix is `[t]ₓ`; it vanishes when the chosen
centre is also in the null space of the second camera. The images of one space point correspond.
-/

open Matrix MultipleViewGeometry

namespace MathlibExtTest.Geometry.MultipleView.FundamentalMatrix

/-- The camera `[I | 0]`. -/
def standardCamera : Matrix (Fin 3) (Fin 4) ℝ := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0]

/-- A right inverse of `standardCamera`. -/
def standardCameraRightInv : Matrix (Fin 4) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0; 0, 0, 1; 0, 0, 0]

theorem standardCamera_mul_rightInv : standardCamera * standardCameraRightInv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [standardCamera, standardCameraRightInv]

-- `[I | 0]` is a projective camera.
example : IsProjectiveCamera standardCamera := by
  unfold IsProjectiveCamera
  apply le_antisymm
  · simpa using rank_le_card_height standardCamera
  · calc 3 = (standardCamera * standardCameraRightInv).rank := by
          rw [standardCamera_mul_rightInv, rank_one]; simp
      _ ≤ standardCamera.rank := rank_mul_le_left _ _

-- The zero matrix is not a projective camera.
example : ¬ IsProjectiveCamera 0 := by
  simp [IsProjectiveCamera, rank_zero]

-- The centre of `[I | 0]` is `(0, 0, 0, 1)`.
example : IsCameraCentre standardCamera ![0, 0, 0, 1] := by
  unfold IsCameraCentre
  ext v
  rw [Submodule.mem_span_singleton, LinearMap.mem_ker, mulVecLin_apply]
  constructor
  · rintro ⟨a, rfl⟩
    ext i
    fin_cases i <;> simp [standardCamera, mulVec, dotProduct, Fin.sum_univ_four]
  · intro hv
    have h0 := congrFun hv 0
    have h1 := congrFun hv 1
    have h2 := congrFun hv 2
    simp [standardCamera, mulVec, dotProduct, Fin.sum_univ_four] at h0 h1 h2
    refine ⟨v 3, ?_⟩
    ext i
    fin_cases i <;> simp [h0, h1, h2]

-- The cross-product matrix multiplies as the cross product.
example (a b : Fin 3 → ℝ) : crossMatrix a *ᵥ b = crossProduct a b := by
  simp [crossMatrix, LinearMap.toMatrix'_mulVec]

-- The cross-product matrix is skew-symmetric.
example (a : Fin 3 → ℝ) : (crossMatrix a)ᵀ = -crossMatrix a := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [crossMatrix, LinearMap.toMatrix'_apply, cross_apply]

-- The epipole of `[I | t]` with respect to the centre `(0, 0, 0, 1)` of `[I | 0]` is `t`.
example (t : Fin 3 → ℝ) :
    epipole !![1, 0, 0, t 0; 0, 1, 0, t 1; 0, 0, 1, t 2] ![0, 0, 0, 1] = t := by
  ext i
  fin_cases i <;> simp [epipole, mulVec, dotProduct, Fin.sum_univ_four]

-- For `P = [I | 0]` and `P' = [I | t]`, the pseudoinverse of `P` is `[I; 0]` and `F = [t]ₓ`.
example (t : Fin 3 → ℝ) :
    fundamentalMatrix standardCamera !![1, 0, 0, t 0; 0, 1, 0, t 1; 0, 0, 1, t 2] ![0, 0, 0, 1] =
      crossMatrix t := by
  have hpinv : toEuclideanLin.symm (toEuclideanLin standardCamera).pseudoinverse =
      standardCameraRightInv := by
    have hmp : standardCameraRightInv = standardCamera.moorePenrose := by
      apply IsMoorePenroseInverse.eq_moorePenrose
      refine ⟨by rw [standardCamera_mul_rightInv, Matrix.one_mul],
        by rw [Matrix.mul_assoc, standardCamera_mul_rightInv, Matrix.mul_one],
        by rw [standardCamera_mul_rightInv, transpose_one], ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [standardCamera, standardCameraRightInv, transpose_apply]
    rw [hmp]
    simp only [toEuclideanLin_eq_toLin_orthonormal, toLin_symm]
    rw [LinearMap.toMatrix_pseudoinverse, LinearMap.toMatrix_toLin]
  have he : epipole !![1, 0, 0, t 0; 0, 1, 0, t 1; 0, 0, 1, t 2] ![0, 0, 0, 1] = t := by
    ext i
    fin_cases i <;> simp [epipole, mulVec, dotProduct, Fin.sum_univ_four]
  have hP' : !![(1 : ℝ), 0, 0, t 0; 0, 1, 0, t 1; 0, 0, 1, t 2] * standardCameraRightInv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [standardCameraRightInv]
  rw [fundamentalMatrix, he, hpinv, Matrix.mul_assoc, hP', Matrix.mul_one]

-- The fundamental matrix vanishes when the second camera also kills the chosen centre.
example (P P' : Matrix (Fin 3) (Fin 4) ℝ) (C : Fin 4 → ℝ) (h : P' *ᵥ C = 0) :
    fundamentalMatrix P P' C = 0 := by
  simp [fundamentalMatrix, epipole, h, crossMatrix]

-- The images of one space point under the two cameras correspond.
example (P P' : Matrix (Fin 3) (Fin 4) ℝ) (X : Fin 4 → ℝ) (h : P *ᵥ X ≠ 0)
    (h' : P' *ᵥ X ≠ 0) : Corresponds P P' (P *ᵥ X) (P' *ᵥ X) :=
  ⟨h, h', X, ⟨1, (one_smul ℝ _).symm⟩, 1, (one_smul ℝ _).symm⟩

end MathlibExtTest.Geometry.MultipleView.FundamentalMatrix
