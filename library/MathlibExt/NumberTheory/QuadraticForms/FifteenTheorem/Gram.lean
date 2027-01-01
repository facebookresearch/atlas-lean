/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.Basic

/-!
# The fifteen theorem: Gram matrices of vectors

For integer vectors `v 0, …, v (k - 1)` in `ℤⁿ` and an integer matrix `Q`, the Gram matrix
`gram Q v` has entries `bil Q (v i) (v j)`. Its form is the restriction of the form of `Q` to the
span of the vectors: `evalQ Q (∑ i, z i • v i) = evalQ (gram Q v) z`. Hence whatever `gram Q v`
represents, `Q` represents; when `Q` is positive definite, the form of `gram Q v` takes no
negative value, and its entries satisfy the Cauchy–Schwarz inequality.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.FifteenTheorem

open Matrix

variable {k l n : ℕ}

/-- The Gram matrix of the vectors `v i` under the bilinear form of `Q`. -/
def gram (Q : Matrix (Fin n) (Fin n) ℤ) (v : Fin k → Fin n → ℤ) : Matrix (Fin k) (Fin k) ℤ :=
  Matrix.of fun i j => bil Q (v i) (v j)

/-- The matrix whose columns are the vectors `v i`. -/
def colMat (v : Fin k → Fin n → ℤ) : Matrix (Fin n) (Fin k) ℤ :=
  Matrix.of fun a i => v i a

theorem colMat_mulVec (v : Fin k → Fin n → ℤ) (z : Fin k → ℤ) :
    colMat v *ᵥ z = ∑ i, z i • v i := by
  ext a
  simp [colMat, mulVec, dotProduct, Finset.sum_apply, mul_comm]

theorem gram_eq (Q : Matrix (Fin n) (Fin n) ℤ) (v : Fin k → Fin n → ℤ) :
    gram Q v = (colMat v)ᵀ * Q * colMat v := by
  ext i j
  simp_rw [Matrix.mul_apply, Finset.sum_mul]
  simp only [gram, bil_apply, colMat, of_apply, transpose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- The bilinear form of a Gram matrix is that of `Q` on the corresponding combinations. -/
theorem bil_gram (Q : Matrix (Fin n) (Fin n) ℤ) (v : Fin k → Fin n → ℤ) (z w : Fin k → ℤ) :
    bil (gram Q v) z w = bil Q (∑ i, z i • v i) (∑ i, w i • v i) := by
  rw [gram_eq, bil_transpose_mul_mul, colMat_mulVec, colMat_mulVec]

/-- `evalQ Q (∑ i, z i • v i) = evalQ (gram Q v) z`. -/
theorem evalQ_sum_smul (Q : Matrix (Fin n) (Fin n) ℤ) (v : Fin k → Fin n → ℤ) (z : Fin k → ℤ) :
    evalQ Q (∑ i, z i • v i) = evalQ (gram Q v) z := by
  rw [evalQ_eq_bil, evalQ_eq_bil, bil_gram]

/-- Whatever the Gram matrix of some vectors represents, `Q` represents. -/
theorem Represents.of_gram {Q : Matrix (Fin n) (Fin n) ℤ} {v : Fin k → Fin n → ℤ} {m : ℤ}
    (h : Represents (gram Q v) m) : Represents Q m := by
  obtain ⟨z, hz⟩ := h
  exact ⟨∑ i, z i • v i, by rw [evalQ_sum_smul, hz]⟩

/-- The Gram matrix of combinations `w j = ∑ i, u j i • v i`. -/
theorem gram_sum_smul (Q : Matrix (Fin n) (Fin n) ℤ) (v : Fin k → Fin n → ℤ)
    (u : Fin l → Fin k → ℤ) :
    gram Q (fun j => ∑ i, u j i • v i) = Matrix.of fun j j' => bil (gram Q v) (u j) (u j') := by
  ext j j'
  change bil Q _ _ = bil (gram Q v) _ _
  rw [bil_gram]

theorem evalQ_gram_nonneg {Q : Matrix (Fin n) (Fin n) ℤ} (hQ : Q.PosDef) (v : Fin k → Fin n → ℤ)
    (z : Fin k → ℤ) : 0 ≤ evalQ (gram Q v) z := by
  rw [← evalQ_sum_smul]
  exact evalQ_nonneg_of_posDef hQ _

/-- **Cauchy–Schwarz** for the entries of a Gram matrix under a positive definite `Q`. -/
theorem gram_sq_le {Q : Matrix (Fin n) (Fin n) ℤ} (hQ : Q.PosDef) (v : Fin k → Fin n → ℤ)
    (i j : Fin k) : gram Q v i j ^ 2 ≤ gram Q v i i * gram Q v j j :=
  by
    have h := bil_sq_le hQ.isHermitian.isSymm (evalQ_nonneg_of_posDef hQ) (v i) (v j)
    rwa [evalQ_eq_bil, evalQ_eq_bil] at h

end MathlibExt.NumberTheory.FifteenTheorem
