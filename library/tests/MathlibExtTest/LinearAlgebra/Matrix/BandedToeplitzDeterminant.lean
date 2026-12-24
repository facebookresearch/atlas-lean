/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.BandedToeplitzDeterminant
import Mathlib.Data.Sym.Card
import Mathlib.Tactic

namespace BandedToeplitzDeterminantTest
open Matrix Matrix.BandedToeplitz Polynomial Finset
open scoped Matrix Polynomial BigOperators

private abbrev pair : Fin 2 → ℂ := ![2, 3]

private abbrev repeated : Fin 3 → ℂ := fun _ ↦ 1

private abbrev triple : Fin 3 → ℂ := ![1, 2, 3]

-- Width three means two roots and p = 1. In row-minus-column order the 6 is above
-- the main diagonal and the 1 is below it. Determinants alone cannot detect a transpose.

private lemma tridiagonal : sectionMatrix pair 1 1 3 = !![-5, 6, 0; 1, -5, 6; 0, 1, -5] := by
  have poly : (∏ i, (X - C (pair i))) = X ^ 2 - 5 * X + 6 := by
    apply Polynomial.funext; intro x; norm_num [pair, Fin.prod_univ_succ]; ring
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [sectionMatrix, poly, coeff_add, coeff_sub, coeff_X_pow, coeff_X]

example : (sectionMatrix pair 1 1 3).det = -65 ∧
    MvPolynomial.eval pair (MvPolynomial.hsymm (Fin 2) ℂ 3) = 65 := by
  have t : (sectionMatrix pair 1 1 3).det = -65 := by rw [tridiagonal, det_fin_three]; norm_num
  refine ⟨t, ?_⟩; have h := det_sectionMatrix pair 1 1 3
  rw [t, det_fin_one] at h; norm_num at h; exact h.symm

-- Here all the roots coincide, so division by a Vandermonde would be invalid.

private lemma h_ones (k : ℕ) : MvPolynomial.eval repeated (MvPolynomial.hsymm (Fin 3) ℂ k) =
    ((3 + k - 1).choose k : ℕ) := by
  simp [MvPolynomial.hsymm, MvPolynomial.eval, ← Multiset.prod_hom', repeated,
    Sym.card_sym_eq_choose]

example : (sectionMatrix repeated 1 2 3).det = 10 := by
  rw [det_sectionMatrix, det_fin_two]; norm_num [h_ones, Nat.choose]

private lemma repeatedMatrix :
    sectionMatrix repeated 1 2 3 = !![3, -1, 0; -3, 3, -1; 1, -3, 3] := by
  have poly : (∏ i, (X - C (repeated i))) = X ^ 3 - 3 * X ^ 2 + 3 * X - 1 := by
    norm_num [repeated, Fin.prod_univ_succ]; ring
  ext i j; simp only [sectionMatrix, of_apply, poly]; fin_cases i <;> fin_cases j <;>
    norm_num [coeff_sub, coeff_add, coeff_X_pow, coeff_X, Polynomial.coeff_one]

example : (sectionMatrix repeated 1 2 3).det = 10 ∧ (vandermonde repeated).det = 0 := by
  constructor
  · rw [repeatedMatrix, det_fin_three]; norm_num
  · rw [det_vandermonde_eq_zero_iff]; exact ⟨0, 1, rfl, by decide⟩

-- The rectangular alternant uses exponents 0,3,4, not consecutive powers. Its
-- determinant is 170 and the ordinary Vandermonde is 2, giving 85.
example : (sectionMatrix triple 1 2 2).det = 85 := by
  have inj : Function.Injective triple := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [triple]
  rw [det_eq_alternant_div triple inj 1 2 2 (by decide), det_fin_three, det_fin_three]
  norm_num [triple, vandermonde_apply]

end BandedToeplitzDeterminantTest
