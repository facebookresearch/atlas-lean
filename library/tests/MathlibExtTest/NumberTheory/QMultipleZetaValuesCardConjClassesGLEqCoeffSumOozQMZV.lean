/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QMultipleZetaValuesCardConjClassesGLEqCoeffSumOozQMZV
import Mathlib.Data.ZMod.Basic

/-! # Tests for class numbers of finite general linear groups via OOZ-qMZVs -/

open MetaMathlibExt PowerSeries

private lemma card_sub_one : (Fintype.card (ZMod 3) : ℚ) - 1 = 2 := by
  norm_num [ZMod.card]

example : (Nat.card (ConjClasses (GL (Fin 0) (ZMod 3))) : ℚ) = 1 := by
  have hzero (k : ℕ) (ks : List ℕ) : constantCoeff (oozQMZV (k :: ks)) = 0 := by
    simpa only [coeff_zero_eq_constantCoeff_apply] using coeff_zero_oozQMZV_cons k ks
  simpa [Finset.sum_range_succ, List.replicate_succ, oozQMZV_nil, hzero]
    using card_conjClasses_GL_eq_coeff_sum_oozQMZV (ZMod 3) 0 2 (by omega)

example : (Nat.card (ConjClasses (GL (Fin 1) (ZMod 3))) : ℚ) = 2 := by
  have hI : Finset.Ioo 0 2 = {1} := by decide
  have h1 : coeff 1 (oozQMZV [1]) = 1 := by
    rw [coeff_oozQMZV_cons]
    simp [hI, oozQMZVPartial_nil, coeff_succ_X_mul, constantCoeff_inv]
  exact card_conjClasses_GL_eq_coeff_sum_oozQMZV (ZMod 3) 1 1 le_rfl |>.trans
    (by norm_num [Finset.sum_range_succ, List.replicate_succ, oozQMZV_nil, coeff_one, h1,
      ZMod.card])

example : (Nat.card (ConjClasses (GL (Fin 2) (ZMod 3))) : ℚ) = 8 := by
  have hI₁ : Finset.Ioo 0 1 = ∅ := by decide
  have hI₂ : Finset.Ioo 0 2 = {1} := by decide
  have hI₃ : Finset.Ioo 0 3 = insert 1 {2} := by decide
  have hu : (1 - X : ℚ⟦X⟧) * (1 - X)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  have hInv : coeff 1 ((1 - X : ℚ⟦X⟧)⁻¹) = 1 := by
    have h := congrArg (coeff 1) hu
    simpa [sub_mul, coeff_succ_X_mul, constantCoeff_inv, coeff_one, sub_eq_zero] using h
  have h1 : coeff 2 (oozQMZV [1]) = 2 := by
    rw [coeff_oozQMZV_cons]
    norm_num [hI₃, Finset.sum_insert, oozQMZVPartial_nil, coeff_X_pow_mul',
      coeff_zero_eq_constantCoeff_apply, constantCoeff_inv, hInv]
  have h2 : coeff 2 (oozQMZV [1, 1]) = 1 := by
    rw [coeff_oozQMZV_cons]
    have hs : oozQMZVPartial [1] 2 = (1 - X : ℚ⟦X⟧)⁻¹ := by
      simp [oozQMZVPartial, hI₂]
    have hz : oozQMZVPartial [1] 1 = 0 := by simp [oozQMZVPartial, hI₁]
    simp only [hI₃, Finset.sum_insert (by decide : 1 ∉ ({2} : Finset ℕ)),
      Finset.sum_singleton, pow_one, hz, mul_zero, zero_add, hs, mul_assoc]
    rw [coeff_X_pow_mul']
    norm_num [coeff_zero_eq_constantCoeff_apply, constantCoeff_inv]
  refine (card_conjClasses_GL_eq_coeff_sum_oozQMZV (ZMod 3) 2 2 le_rfl).trans ?_
  norm_num [card_sub_one, Finset.sum_range_succ, List.replicate_succ, oozQMZV_nil, coeff_one, h1, h2]

example :
    (∑ r ∈ Finset.range 3, (2 : ℚ) ^ r * coeff 2 (oozQMZV (List.replicate r 1))) =
      ∑ r ∈ Finset.range 5, (2 : ℚ) ^ r * coeff 2 (oozQMZV (List.replicate r 1)) := by
  have h₁ := card_conjClasses_GL_eq_coeff_sum_oozQMZV (ZMod 3) 2 2 le_rfl
  have h₂ := card_conjClasses_GL_eq_coeff_sum_oozQMZV (ZMod 3) 2 4 (by omega)
  simpa only [card_sub_one] using h₁.symm.trans h₂
