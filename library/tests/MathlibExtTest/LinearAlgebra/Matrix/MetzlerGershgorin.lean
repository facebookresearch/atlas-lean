/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.MetzlerGershgorin
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for the row- and column-sum eigenvalue bounds of Metzler matrices

Concrete `2 × 2` checks of `MathlibExt.LinearAlgebra.Matrix.MetzlerGershgorin`:

* the bounds are attained: `!![-3, 1; 2, -4]` has the eigenvalue `-2`, equal to both row sums,
  and of its column sums `-1, -3` only the first one bounds that eigenvalue;
* `!![-1, 3; 0, -4]` has negative column sums but a positive first row sum, so only the
  column criterion shows that it is Hurwitz, and its transpose needs the row criterion;
* the Metzler hypothesis cannot be dropped: `!![1, 0; -2, -1]` has negative column sums and row
  sums `1, -3`, but the eigenvalue `1`, so it is not Hurwitz.
-/

@[expose] public section

namespace MathlibExtTest.LinearAlgebra.Matrix.MetzlerGershgorin

open _root_.Matrix

/-- A complex root of `(z - M₀₀)(z - M₁₁) - M₀₁ M₁₀` lies in the spectrum of `M`. -/
private theorem mem_spectrum_of_charEq {M : Matrix (Fin 2) (Fin 2) ℝ} {z : ℂ}
    (h : (z - M 0 0) * (z - M 1 1) - M 0 1 * M 1 0 = 0) :
    z ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)) := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.algebraMap_matrix_apply, Matrix.map_apply]
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one]
  simp only [Complex.coe_algebraMap, Algebra.algebraMap_self, RingHom.id_apply, zero_sub]
  linear_combination h

/-- **Metzler test matrix with a tight row bound.** `!![-3, 1; 2, -4]`, with row sums `-2, -2`,
column sums `-1, -3` and eigenvalues `-2, -5`.

Source: R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed. (2013), §6.1, Theorem 6.1.1
(the bound it tests). -/
def tight : Matrix (Fin 2) (Fin 2) ℝ := !![-3, 1; 2, -4]

private theorem tight_metzler : ∀ i j, i ≠ j → 0 ≤ tight i j := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [tight]

private theorem neg_two_mem_spectrum_tight : (-2 : ℂ) ∈ spectrum ℂ (tight.map (algebraMap ℝ ℂ)) :=
  mem_spectrum_of_charEq (by norm_num [tight])

/-- The row bound is attained: the eigenvalue `-2` equals the row sums. -/
example : ∃ i, ((-2 : ℂ)).re ≤ ∑ j, tight i j ∧ ∑ j, tight i j = -2 := by
  obtain ⟨i, hi⟩ := exists_re_le_sum_row_of_mem_spectrum tight_metzler neg_two_mem_spectrum_tight
  refine ⟨i, hi, ?_⟩
  fin_cases i <;> norm_num [tight, Fin.sum_univ_two]

/-- The column bound picks the first column: the second column sum `-3` is below `-2`. -/
example : ∀ j, ((-2 : ℂ)).re ≤ ∑ i, tight i j → j = 0 := by
  intro j hj
  fin_cases j
  · rfl
  · norm_num [tight, Fin.sum_univ_two] at hj

example : ∃ j, ((-2 : ℂ)).re ≤ ∑ i, tight i j :=
  exists_re_le_sum_col_of_mem_spectrum tight_metzler neg_two_mem_spectrum_tight

/-- **Metzler test matrix for the column criterion.** `!![-1, 3; 0, -4]`, with column sums
`-1, -1` and row sums `2, -4`.

Source: R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed. (2013), §6.1, Theorem 6.1.1
(the bound it tests). -/
def colOnly : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 3; 0, -4]

private theorem colOnly_metzler : ∀ i j, i ≠ j → 0 ≤ colOnly i j := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [colOnly]

example : colOnly.IsHurwitz := by
  refine isHurwitz_of_sum_col_neg colOnly_metzler fun j => ?_
  fin_cases j <;> norm_num [colOnly, Fin.sum_univ_two]

/-- The row criterion does not apply to `colOnly`: its first row sums to `2`. -/
example : ¬ ∀ i, ∑ j, colOnly i j < 0 := by
  intro h
  have := h 0
  norm_num [colOnly, Fin.sum_univ_two] at this

/-- The transpose `!![-1, 0; 3, -4]` is Hurwitz by the row criterion. -/
example : Matrix.IsHurwitz colOnlyᵀ := by
  refine isHurwitz_of_sum_row_neg (fun i j hij => colOnly_metzler j i (Ne.symm hij)) fun i => ?_
  fin_cases i <;> norm_num [colOnly, Fin.sum_univ_two]

/-- **Non-Metzler test matrix.** `!![1, 0; -2, -1]`, with the off-diagonal entry `-2` and
column sums `-1, -1`.

Source: R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed. (2013), §6.1, Theorem 6.1.1
(the hypothesis it tests). -/
def notMetzler : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; -2, -1]

example : ∀ j, ∑ i, notMetzler i j < 0 := by
  intro j
  fin_cases j <;> norm_num [notMetzler, Fin.sum_univ_two]

/-- Without the Metzler hypothesis, negative column sums do not make a matrix Hurwitz:
`notMetzler` has the eigenvalue `1`. -/
example : ¬ notMetzler.IsHurwitz := by
  intro h
  have h1 : (1 : ℂ) ∈ spectrum ℂ (notMetzler.map (algebraMap ℝ ℂ)) :=
    mem_spectrum_of_charEq (by norm_num [notMetzler])
  have := h 1 h1
  norm_num at this

end MathlibExtTest.LinearAlgebra.Matrix.MetzlerGershgorin
