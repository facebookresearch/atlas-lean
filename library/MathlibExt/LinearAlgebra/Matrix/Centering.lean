/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul

/-!
# Centering matrix

For a finite index type `ι`, let `n = |ι|` and let `J` be the `ι × ι` matrix of ones.
The real matrix `H = I - n⁻¹ • J` is symmetric; multiplying on the right by `H` subtracts
from each entry the mean of its row.
-/

@[expose] public section

namespace Matrix

/-- On a finite type `ι` with decidable equality, the real centering matrix is
`H = I - (|ι| : ℝ)⁻¹ • J`, where every entry of `J` is one. -/
noncomputable def centering (ι : Type*) [Fintype ι] [DecidableEq ι] : Matrix ι ι ℝ :=
  1 - (Fintype.card ι : ℝ)⁻¹ • Matrix.of fun _ _ => (1 : ℝ)

/-- On any finite type `ι` with decidable equality, the centering matrix satisfies `Hᵀ = H`. -/
@[simp] theorem transpose_centering (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (centering ι)ᵀ = centering ι := by
  ext i j
  simp [centering, Matrix.one_apply, eq_comm]

/-- For any real matrix `X` with columns indexed by a finite type `ι` with decidable equality,
right centering subtracts the row mean: `(X H)ᵢⱼ = Xᵢⱼ - (∑ₖ Xᵢₖ) / |ι|`. -/
theorem mul_centering_apply {m ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix m ι ℝ)
    (i : m) (j : ι) : (X * centering ι) i j = X i j - (∑ k, X i k) / Fintype.card ι := by
  rw [Matrix.mul_apply]
  simp [centering, mul_sub, Finset.sum_sub_distrib, Matrix.one_apply, div_eq_mul_inv,
    Finset.sum_mul]

end Matrix
