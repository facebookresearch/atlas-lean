/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.LogDetTrace
public import MathlibExt.LinearAlgebra.Matrix.MatrixFractionalConvex
public import Mathlib.Analysis.Convex.Function

/-! # Convexity inequalities for precision matrices

The supporting-plane bound for log determinant follows from the log-determinant trace bound.
The weighted trace of the matrix-fractional term is a sum of vector matrix-fractional terms.
-/

@[expose] public section

namespace Matrix

open Real
open scoped MatrixOrder

/-- The logarithm of the determinant is concave on the cone of real positive definite matrices
on any finite index type with decidable equality, including the empty type.

Sources: S. Boyd and L. Vandenberghe, *Convex Optimization*, §3.1.5 (log-determinant). -/
theorem concaveOn_log_det_posDef {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ConcaveOn ℝ {A : Matrix ι ι ℝ | A.PosDef} (fun A => log A.det) := by
  have hconv : Convex ℝ {A : Matrix ι ι ℝ | A.PosDef} := by
    intro A hA B hB a b ha hb hab
    change A.PosDef at hA
    change B.PosDef at hB
    rcases ha.eq_or_lt with rfl | ha
    · simpa [show b = 1 by linarith] using hB
    · exact (hA.smul ha).add_posSemidef (hB.posSemidef.smul hb)
  refine ⟨hconv, ?_⟩
  intro A hA B hB a b ha hb hab
  let C := a • A + b • B
  have hC : C.PosDef := hconv hA hB ha hb hab
  have bound (X : Matrix ι ι ℝ) (hX : X.PosDef) :
      log X.det - log C.det ≤ (X * C⁻¹).trace - Fintype.card ι := by
    have h := hX.log_det_mul_le_trace hC.inv
    rwa [det_nonsing_inv, Ring.inverse_eq_inv, log_mul hX.det_pos.ne' (inv_ne_zero hC.det_pos.ne'),
      log_inv, ← sub_eq_add_neg] at h
  have htr : a * (A * C⁻¹).trace + b * (B * C⁻¹).trace = Fintype.card ι := by
    calc
      _ = (C * C⁻¹).trace := by simp [C, add_mul, trace_add, trace_smul]
      _ = _ := by rw [mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hC.det_pos.ne'), trace_one]
  change a * log A.det + b * log B.det ≤ log C.det
  linarith [mul_le_mul_of_nonneg_left (bound A hA) ha,
    mul_le_mul_of_nonneg_left (bound B hB) hb, congrArg (· * log C.det) hab,
    congrArg (· * (Fintype.card ι : ℝ)) hab]

/-- For positive definite real `A,B`, a positive semidefinite real weight `Z`, rectangular
real matrices `U,V` of matching sizes, and nonnegative weights `a,b` summing to one,
`tr(P⁻¹ Cᵀ Z C)` at the joint average of `(A,U)` and `(B,V)` does not exceed its average.

Sources: S. Boyd and L. Vandenberghe, *Convex Optimization*, Example 3.4 (matrix fractional
function); weighted trace form derived here. -/
theorem trace_inv_quadratic_convex {m p : ℕ} {A B : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) {Z : Matrix (Fin m) (Fin m) ℝ} (hZ : Z.PosSemidef)
    (U V : Matrix (Fin m) (Fin p) ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ((a • A + b • B)⁻¹ * (a • U + b • V)ᵀ * Z * (a • U + b • V)).trace ≤
      a * (A⁻¹ * Uᵀ * Z * U).trace + b * (B⁻¹ * Vᵀ * Z * V).trace := by
  let R := CFC.sqrt Z
  have hR : R.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Z)
  have hRR : Rᵀ * R = Z := by
    rw [← conjTranspose_eq_transpose_of_trivial, hR.isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self Z (nonneg_iff_posSemidef.mpr hZ)
  have rep (K : Matrix (Fin p) (Fin p) ℝ) (T : Matrix (Fin m) (Fin p) ℝ) :
      (K⁻¹ * Tᵀ * Z * T).trace = ∑ i, (R * T) i ⬝ᵥ (K⁻¹ *ᵥ (R * T) i) := by
    calc
      _ = ((K⁻¹ * (R * T)ᵀ) * (R * T)).trace := by
        simp only [← hRR, transpose_mul, Matrix.mul_assoc]
      _ = ((R * T) * (K⁻¹ * (R * T)ᵀ)).trace := trace_mul_comm _ _
      _ = _ := rfl
  rw [rep, rep, rep]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Matrix.mul_add, Matrix.mul_smul]
  apply Finset.sum_le_sum
  intro i _
  have row : (a • (R * U) + b • (R * V)) i = a • (R * U) i + b • (R * V) i := by
    funext j
    simp only [Matrix.add_apply, Matrix.smul_apply, Pi.add_apply, Pi.smul_apply]
  rw [row]
  simpa only [show 1 - a = b by linarith] using
    dotProduct_inv_mulVec_convex_comb_le A B hA hB ((R * U) i) ((R * V) i) a ha (by linarith)

end Matrix
