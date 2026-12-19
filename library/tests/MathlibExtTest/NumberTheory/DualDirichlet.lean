/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DualDirichlet

-- For two coefficients the error is quadratic in the side length, not linear.
example (α : Fin 2 → ℝ) : ∃ b : Fin 2 → ℤ, b ≠ 0 ∧ (∀ i, |b i| ≤ 3) ∧
    ∃ p : ℤ, |(∑ i, b i * α i) - p| < 1 / 9 := by
  have h := Real.exists_int_vector_abs_linearForm_sub_lt (d := 2) (Q := 3)
    (by decide) (by decide) α
  norm_num at h ⊢
  exact h

-- The newly admitted case `Q = 1`: coefficients in `{-1, 0, 1}` and error below `1`.
example (α : Fin 1 → ℝ) : ∃ b : Fin 1 → ℤ, b ≠ 0 ∧ (∀ i, |b i| ≤ 1) ∧
    ∃ p : ℤ, |(∑ i, b i * α i) - p| < 1 := by
  simpa using Real.exists_int_vector_abs_linearForm_sub_lt (d := 1) (Q := 1)
    (by decide) (by decide) α
