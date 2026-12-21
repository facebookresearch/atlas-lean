/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QMultipleZetaValuesOozQMZVEqSzStarQMZVSzDualIndex
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.NormNum

/-!
# Tests for OOZ/SZ-star duality

Checks the empty index and coefficients of positive and zero-containing indices.
-/

open PowerSeries MetaMathlibExt

namespace MathlibExtTest.NumberTheory.QMultipleZetaValuesOozQMZVEqSzStarQMZVSzDualIndex

example : oozQMZV [] = szStarQMZV [] := by
  simpa [szDualIndex, szWord, szIndexOfWordAux] using
    oozQMZV_eq_szStarQMZV_szDualIndex [] (by simp)

example : oozQMZV [2] = szStarQMZV [1, 0] := by
  simpa only [szDualIndex_two] using oozQMZV_eq_szStarQMZV_szDualIndex [2] (by simp)

example : coeff 2 (szStarQMZV [1, 0]) = 3 := by
  rw [← szDualIndex_two, ← oozQMZV_eq_szStarQMZV_szDualIndex [2] (by simp),
    coeff_oozQMZV_cons]
  have hI : Finset.Ioo 0 3 = {1, 2} := by decide
  have h₀ : Finset.antidiagonal 0 = {(0, 0)} := by decide
  have h₁ : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  have h₂ : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  have hi : (1 - X : ℚ⟦X⟧)⁻¹ = mk (fun _ => 1) := by
    apply (inv_eq_iff_mul_eq_one (by simp)).mpr
    exact mk_one_mul_one_sub_eq_one ℚ
  norm_num [hI, oozQMZVPartial, pow_two, coeff_mul, h₀, h₁, h₂,
    coeff_zero_eq_constantCoeff, coeff_X, hi]

example : coeff 3 (szStarQMZV [2, 0]) = 2 := by
  have hd : szDualIndex [2, 0] = [2, 0] := by decide
  rw [← hd, ← oozQMZV_eq_szStarQMZV_szDualIndex [2, 0] (by simp),
    coeff_oozQMZV_cons]
  have hI₂ : Finset.Ioo 0 2 = {1} := by decide
  have hI₃ : Finset.Ioo 0 3 = {1, 2} := by decide
  have hI₄ : Finset.Ioo 0 4 = {1, 2, 3} := by decide
  have h₀ : Finset.antidiagonal 0 = {(0, 0)} := by decide
  have h₁ : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  have h₂ : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  have h₃ : Finset.antidiagonal 3 = {(0, 3), (1, 2), (2, 1), (3, 0)} := by decide
  have hi : coeff 1 ((1 - X ^ 2 : ℚ⟦X⟧)⁻¹) = 0 := by
    rw [coeff_inv]
    norm_num [h₁, coeff_zero_eq_constantCoeff]
  simp only [pow_two] at hi
  norm_num [hI₂, hI₃, hI₄, oozQMZVPartial, pow_two, coeff_mul, h₀, h₁, h₂, h₃,
    coeff_zero_eq_constantCoeff, coeff_X, coeff_X_pow, hi]

example : oozQMZV [2, 1] = szStarQMZV [1, 1, 0] := by
  have hd : szDualIndex [2, 1] = [1, 1, 0] := by decide
  simpa only [hd] using oozQMZV_eq_szStarQMZV_szDualIndex [2, 1] (by simp)

example : oozQMZV [2, 0, 1] = szStarQMZV [1, 2, 0] := by
  have hd : szDualIndex [2, 0, 1] = [1, 2, 0] := by decide
  simpa only [hd] using oozQMZV_eq_szStarQMZV_szDualIndex [2, 0, 1] (by simp)

end MathlibExtTest.NumberTheory.QMultipleZetaValuesOozQMZVEqSzStarQMZVSzDualIndex
