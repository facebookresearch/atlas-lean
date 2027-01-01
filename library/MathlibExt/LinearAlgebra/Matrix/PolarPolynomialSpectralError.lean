/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.PolarPolynomialIterationTendstoPolarNewtonSchulzIterateOfCompactSvd
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.Positivity

/-! # Exact spectral errors against the canonical polar factor

The spectral error of a signed diagonal output in the compact input frames is the sup norm of the
discrepancies of its entries from one: zero sup norm at rank zero, where the diagonal is empty, and
otherwise the largest absolute discrepancy. The error of an iterate,
`oddPolarPolynomialEval_iterate_error`, is in
`MathlibExt.LinearAlgebra.Matrix.OddPolarPolynomialIterateError`.

## References

- [N. Amsel, D. Persson, C. Musco and R. M. Gower, *The Polar Express*
  ((3)–(6), Appendix E)][amsel2025polarexpressv5].
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace Matrix

open Polynomial

variable {m n r : ℕ}

private lemma l2_opNorm_mul_of_transpose_mul_self_eq_one
    (U : Matrix (Fin m) (Fin r) ℝ) (D : Matrix (Fin r) (Fin n) ℝ) (hU : Uᵀ * U = 1) :
    ‖U * D‖ = ‖D‖ := by
  have he : (U * D)ᴴ * (U * D) = Dᴴ * D := by
    simp only [conjTranspose_eq_transpose_of_trivial, transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Uᵀ U, hU, Matrix.one_mul]
  have h := congrArg norm he
  rw [l2_opNorm_conjTranspose_mul_self, l2_opNorm_conjTranspose_mul_self] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by simpa only [pow_two] using h)

/-- Inserting a signed diagonal between two orthonormal column frames
preserves its spectral norm. This is valid also for rank zero.

Derived here from the operator norm of the column Gram matrix and
invariance under transposition.

Source: [N. Amsel, D. Persson, C. Musco and R. M. Gower, *The Polar Express*
(Appendix E)][amsel2025polarexpressv5]. -/
theorem l2_opNorm_orthonormal_factors_diagonal
    (U : Matrix (Fin m) (Fin r) ℝ) (V : Matrix (Fin n) (Fin r) ℝ) (d : Fin r → ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) : ‖U * diagonal d * Vᵀ‖ = ‖d‖ := by
  have htr {a b : ℕ} (X : Matrix (Fin a) (Fin b) ℝ) : ‖Xᵀ‖ = ‖X‖ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose X
  rw [Matrix.mul_assoc, l2_opNorm_mul_of_transpose_mul_self_eq_one U _ hU,
    ← htr (diagonal d * Vᵀ), transpose_mul, transpose_transpose, diagonal_transpose,
    l2_opNorm_mul_of_transpose_mul_self_eq_one V _ hV, l2_opNorm_diagonal]

/-- Every action in the rectangular Gram-power calculus changes sign when
its input changes sign.

Derived here because negating the input leaves its Gram matrix unchanged.

Source: [N. Amsel, D. Persson, C. Musco and R. M. Gower, *The Polar Express*
(§2)][amsel2025polarexpressv5]. -/
theorem oddPolarPolynomialEval_neg_matrix (q : Polynomial ℝ) (X : Matrix (Fin m) (Fin n) ℝ) :
    oddPolarPolynomialEval q (-X) = -(oddPolarPolynomialEval q X) := by
  simp only [oddPolarPolynomialEval, transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]

/-- The spectral error for a fixed diagonal output in the compact input
frames is the sup norm of its coordinate discrepancies from one.
The output diagonal can have either sign and can contain zeros.

Derived here by subtracting the two factorizations before taking the norm.

Source: [N. Amsel, D. Persson, C. Musco and R. M. Gower, *The Polar Express*
(Appendix E)][amsel2025polarexpressv5]. -/
theorem l2_opNorm_polarFactor_sub_of_compact_svd
    (X : Matrix (Fin m) (Fin n) ℝ) (U : Matrix (Fin m) (Fin r) ℝ)
    (V : Matrix (Fin n) (Fin r) ℝ) (s d : Fin r → ℝ) (hU : Uᵀ * U = 1)
    (hV : Vᵀ * V = 1) (hX : X = U * diagonal s * Vᵀ) (hs : ∀ i, 0 < s i) :
    ‖X.polarFactor - U * diagonal d * Vᵀ‖ = ‖fun i => 1 - d i‖ := by
  rw [hX, polarFactor_compact_svd U V s hU hV hs]
  have he : U * Vᵀ - U * diagonal d * Vᵀ = U * diagonal (fun i => 1 - d i) * Vᵀ := by
    have hd : (1 : Matrix (Fin r) (Fin r) ℝ) - diagonal d = diagonal (fun i => 1 - d i) := by
      rw [← diagonal_one, ← diagonal_sub]
    rw [← hd, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
  rw [he, l2_opNorm_orthonormal_factors_diagonal U V _ hU hV]

end Matrix
