/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.IntegerEigenvalueGap

/-! # Tests for integer matrices without large eigenvalues -/

open Matrix
open scoped Nat

-- The matrix of the Fibonacci recurrence has a large eigenvalue.
example : ∃ μ ∈ spectrum ℂ ((!![1, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℂ)),
    2 ≤ ‖μ‖ ^ 8 := by
  refine (exists_two_le_norm_pow_or_mul_pow_sub_one_pow_eq_zero !![1, 1; 1, 0]).resolve_right ?_
  rw [Fintype.card_fin]
  decide +kernel

-- An integer matrix whose eigenvalues all lie in the closed unit disc has no large eigenvalue.
example {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (h : ∀ μ ∈ spectrum ℂ (A.map (Int.castRingHom ℂ)), ‖μ‖ ≤ 1) :
    (A * (A ^ (2 * n)! - 1)) ^ n = 0 := by
  have h1 := exists_two_le_norm_pow_or_mul_pow_sub_one_pow_eq_zero A
  rw [Fintype.card_fin] at h1
  refine h1.resolve_left ?_
  rintro ⟨μ, hμ, h2⟩
  exact absurd (h2.trans (pow_le_one₀ (norm_nonneg μ) (h μ hμ))) (by norm_num)
