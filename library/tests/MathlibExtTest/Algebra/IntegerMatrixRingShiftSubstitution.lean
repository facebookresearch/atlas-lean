/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.IntegerMatrixRingShiftSubstitution
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Ordered words under shift substitution

The off-diagonal entries in size two distinguish the letters. The diagonal
entries distinguish their products. In size three the correction term is
the projection onto the last coordinate.
-/

open IntegerMatrixRingPresentation

noncomputable section

namespace ShiftSubstitutionTest

private abbrev x := FreeAlgebra.ι ℤ false
private abbrev y := FreeAlgebra.ι ℤ true

private abbrev relations (n : ℕ) : TwoSidedIdeal (FreeAlgebra ℤ Bool) :=
  TwoSidedIdeal.span {x ^ n, y ^ n, x * y + y ^ (n - 1) * x ^ (n - 1) - 1}

-- The relation xy + yx = 1 alone cannot detect an exchange of x and y.
example : ∃ Φ : (relations 2).ringCon.Quotient →+* Matrix (Fin 2) (Fin 2) ℤ,
    Φ ((relations 2).ringCon.mk' (x - y + x * y - y * x)) = !![1, 1; -1, -1] := by
  obtain ⟨Φ, hΦ⟩ := exists_shiftSubstitution 2 (by decide)
  refine ⟨Φ, (hΦ (x - y + x * y - y * x)).trans ?_⟩
  simp only [x, y, map_add, map_sub, map_mul, FreeAlgebra.lift_ι_apply]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two, Function.swap]

-- Reversing this word would put the single nonzero entry in the opposite corner.
example : ∃ Φ : (relations 3).ringCon.Quotient →+* Matrix (Fin 3) (Fin 3) ℤ,
    Φ ((relations 3).ringCon.mk' (y ^ 2 * x ^ 2)) = !![0, 0, 0; 0, 0, 0; 0, 0, 1] := by
  obtain ⟨Φ, hΦ⟩ := exists_shiftSubstitution 3 (by decide)
  refine ⟨Φ, (hΦ (y ^ 2 * x ^ 2)).trans ?_⟩
  simp only [x, y, map_mul, map_pow, FreeAlgebra.lift_ι_apply]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [pow_two, Matrix.mul_apply, Fin.sum_univ_three]

end ShiftSubstitutionTest
