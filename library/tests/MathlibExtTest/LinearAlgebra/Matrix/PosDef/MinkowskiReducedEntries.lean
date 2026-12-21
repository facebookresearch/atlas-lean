/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.PosDef.MinkowskiReducedEntries

open Matrix

variable {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ}

-- The diagonal of a reduced positive definite form: `0 < y₁₁ ≤ y₂₂ ≤ ⋯ ≤ y_gg`.
example [NeZero g] (hR : Y.IsMinkowskiReduced) (hY : Y.PosDef) (k l : Fin g) (hkl : k ≤ l) :
    0 < Y 0 0 ∧ Y k k ≤ Y l l :=
  ⟨(hR.pos_and_monotone_diag hY).1, (hR.pos_and_monotone_diag hY).2 hkl⟩

-- Every diagonal entry is positive, with the first one the smallest.
example [NeZero g] (hR : Y.IsMinkowskiReduced) (hY : Y.PosDef) (k : Fin g) :
    0 < Y 0 0 ∧ Y 0 0 ≤ Y k k :=
  ⟨(hR.pos_and_monotone_diag hY).1, hR.monotone_diag (Fin.zero_le k)⟩

-- Monotonicity needs no positivity.
example (hR : Y.IsMinkowskiReduced) {k l : Fin g} (hkl : k ≤ l) : Y k k ≤ Y l l :=
  hR.monotone_diag hkl

-- The off-diagonal bounds.
example (hR : Y.IsMinkowskiReduced) (hY : Y.PosDef) {k l : Fin g} (hkl : k < l) :
    2 * |Y k l| ≤ Y k k :=
  (hR.two_mul_abs_apply_le_and_abs_apply_le_half_min hY).1 hkl

example (hR : Y.IsMinkowskiReduced) (hY : Y.PosDef) {i j : Fin g} (hij : i ≠ j) :
    |Y i j| ≤ min (Y i i) (Y j j) / 2 :=
  (hR.two_mul_abs_apply_le_and_abs_apply_le_half_min hY).2 hij

-- The first bound for a symmetric reduced matrix, below the diagonal as well.
example (hR : Y.IsMinkowskiReduced) (hY : Y.IsSymm) {k l : Fin g} (hkl : k < l) :
    2 * |Y l k| ≤ Y k k := by
  rw [hY.apply k l]
  exact hR.two_mul_abs_apply_le hY hkl

-- In dimension two, a reduced positive definite form has `2 |y₁₂| ≤ y₁₁ ≤ y₂₂`.
example {Y : Matrix (Fin 2) (Fin 2) ℝ} (hR : Y.IsMinkowskiReduced) (hY : Y.PosDef) :
    2 * |Y 0 1| ≤ Y 0 0 ∧ Y 0 0 ≤ Y 1 1 :=
  ⟨(hR.two_mul_abs_apply_le_and_abs_apply_le_half_min hY).1 (by decide),
    hR.monotone_diag (by decide)⟩

-- A matrix with a decreasing diagonal is not reduced.
example : ¬ (!![2, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).IsMinkowskiReduced := fun hR ↦ by
  have := hR.monotone_diag (show (0 : Fin 2) ≤ 1 by decide)
  norm_num at this

-- A symmetric matrix with a large off-diagonal entry is not reduced.
example : ¬ (!![1, 1; 1, 3] : Matrix (Fin 2) (Fin 2) ℝ).IsMinkowskiReduced := fun hR ↦ by
  have := hR.two_mul_abs_apply_le (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
    (show (0 : Fin 2) < 1 by decide)
  norm_num at this
