/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Polynomial.Expand
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.Ring
import MathlibExt.Algebra.Polynomial.ReciprocalZeroOneEvenOdd

/-! # A concrete even–odd decomposition for the third cyclotomic polynomial -/

set_option autoImplicit false

open Polynomial MathlibExt.Algebra.PalindromicZeroOneWanted

private noncomputable def phiThree : ℤ[X] := X ^ 2 + X + 1

private theorem coeff_phiThree (i : ℕ) : phiThree.coeff i = if i ≤ 2 then 1 else 0 := by
  simp only [phiThree, coeff_add, coeff_X_pow, coeff_X, coeff_one]
  split_ifs <;> omega

-- The API returns `X + 1` and `1`, with constant terms `1` and unique shift `1`.
example : ∃ fe fo : ℤ[X],
    fe = X + 1 ∧ fo = 1 ∧ fe.coeff 0 = 1 ∧ fo.coeff 0 = 1 ∧
      let shift (j : ℕ) :=
        Odd j ∧ 0 < j ∧ fo.natDegree = 1 - j ∧
          cyclotomic 3 ℤ = fe.comp (X ^ 2) + X ^ j * fo.comp (X ^ 2)
      shift 1 ∧ ∀ j, shift j → j = 1 := by
  have hf : cyclotomic 3 ℤ = phiThree := cyclotomic_three ℤ
  have hirr : Irreducible phiThree := hf ▸ cyclotomic.irreducible (by decide : 0 < 3)
  have h01 : IsZeroOnePoly phiThree := by
    intro i
    by_cases hi : i ≤ 2
    · exact Or.inr (by rw [coeff_phiThree, ite_eq_left hi])
    · exact Or.inl (by rw [coeff_phiThree, ite_eq_right hi])
  have hdegree : phiThree.natDegree = 2 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · exact natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
        rw [coeff_phiThree, ite_eq_right (not_le.mpr hi)]
    · rw [coeff_phiThree, ite_eq_left le_rfl]
      exact one_ne_zero
  have hrec : IsReciprocalPoly phiThree := by
    apply (isReciprocalPoly_iff _).mpr
    ext i
    rw [coeff_reverse, hdegree, coeff_phiThree, coeff_phiThree]
    by_cases hi : i ≤ 2
    · rw [revAt_le hi, ite_eq_left (by omega : 2 - i ≤ 2), ite_eq_left hi]
    · rw [revAt_eq_self_of_lt (lt_of_not_ge hi)]
  have hfactor : phiThree.comp (X ^ 2) = phiThree * (X ^ 2 - X + 1) := by
    rw [← expand_eq_comp_X_pow]
    simp only [phiThree, map_add, map_pow, expand_X, map_one]
    ring
  have hminus : (X ^ 2 - X + 1 : ℤ[X]).coeff 2 ≠ 0 := by
    simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_one]
    decide
  have hnonunit : ¬ IsUnit (X ^ 2 - X + 1 : ℤ[X]) :=
    not_isUnit_of_natDegree_pos _ (two_pos.trans_le (le_natDegree_of_ne_zero hminus))
  have hred : ¬ Irreducible (phiThree.comp (X ^ 2)) := fun h =>
    (h.isUnit_or_isUnit hfactor).elim hirr.not_isUnit hnonunit
  obtain ⟨fe, ⟨fo, ⟨l, hp, hlUnique⟩, -⟩, -⟩ :=
    existsUnique_evenOdd_zeroOne phiThree 1 h01 hirr hrec (by simpa only [mul_one] using hdegree)
      hred
  obtain ⟨he01, ho01, herec, horec, hl, hlpos, hedeg, hodeg, hdecomp, hconst⟩ := hp
  have he0 : fe.coeff 0 = 1 := (he01 0).resolve_left fun hz => by
    rw [coeff_zero_eq_eval_zero] at hz
    exact hconst (by rw [hz, zero_mul])
  have ho0 : fo.coeff 0 = 1 := (ho01 0).resolve_left fun hz => by
    rw [coeff_zero_eq_eval_zero] at hz
    exact hconst (by rw [hz, mul_zero])
  have hl1 : l = 1 := by
    by_contra hne
    have hlt : 1 < l := by omega
    have hc : phiThree.coeff 1 = 0 := by
      rw [hdecomp, coeff_add, coeff_X_pow_mul', ite_eq_right (not_le.mpr hlt),
        ← expand_eq_comp_X_pow, coeff_expand two_pos,
        ite_eq_right (by decide : ¬ (2 : ℕ) ∣ 1), add_zero]
    rw [coeff_phiThree, ite_eq_left (by decide : (1 : ℕ) ≤ 2)] at hc
    exact one_ne_zero hc
  have ho : fo = 1 := by
    have hdeg0 : fo.natDegree = 0 := by simpa only [hl1, Nat.sub_self] using hodeg
    rw [eq_C_of_natDegree_eq_zero hdeg0, ho0, C_1]
  have he : fe = X + 1 := by
    apply expand_injective (R := ℤ) two_pos
    have hsum : phiThree = expand ℤ 2 fe + X := by
      simpa only [hl1, ho, pow_one, ← expand_eq_comp_X_pow, map_one, mul_one] using hdecomp
    have hexpand : phiThree = expand ℤ 2 (X + 1) + X := by
      simp only [phiThree, map_add, expand_X, map_one]
      ring
    exact add_right_cancel (hsum.symm.trans hexpand)
  subst l
  refine ⟨fe, fo, he, ho, he0, ho0, ⟨hl, hlpos, hodeg, hf.trans hdecomp⟩, ?_⟩
  rintro j ⟨hj, hjpos, hjdeg, hjeq⟩
  exact hlUnique j ⟨he01, ho01, herec, horec, hj, hjpos, hedeg, hjdeg, hf.symm.trans hjeq, hconst⟩
