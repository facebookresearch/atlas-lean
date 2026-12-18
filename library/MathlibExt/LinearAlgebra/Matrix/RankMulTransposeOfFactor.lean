/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Rank of `V Wᵀ` when `V` factors through `W`

For real matrices with `V = A W`, the product `V Wᵀ` has the same rank as `V`. This combines
`Matrix.rank_self_mul_transpose` with `V Vᵀ = (V Wᵀ) Aᵀ`.

## Main declarations

* `Matrix.rank_mul_transpose_eq_of_eq_mul`
-/

@[expose] public section

open Matrix

namespace Matrix

/-- If `V = A * W` over `ℝ`, then `rank (V * Wᵀ) = rank V`. -/
theorem rank_mul_transpose_eq_of_eq_mul {N M m : Type*} [Finite N] [Fintype M] [Fintype m]
    (V : Matrix N m ℝ) (W : Matrix M m ℝ) (A : Matrix N M ℝ)
    (h : V = A * W) :
    (V * Wᵀ).rank = V.rank := by
  have := Fintype.ofFinite N
  apply le_antisymm
  · exact rank_mul_le_left V Wᵀ
  · have h1 : V * Vᵀ = V * Wᵀ * Aᵀ := by
      rw [h, Matrix.transpose_mul, ← Matrix.mul_assoc]
    have h2 : V.rank = (V * Vᵀ).rank := (rank_self_mul_transpose V).symm
    rw [h2, h1]
    exact rank_mul_le_left (V * Wᵀ) Aᵀ

end Matrix
