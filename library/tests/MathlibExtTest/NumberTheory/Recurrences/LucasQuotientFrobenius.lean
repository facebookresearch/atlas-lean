/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.Prime
import MathlibExt.NumberTheory.Recurrences.LucasQuotientFrobenius
import MathlibExtTest.NumberTheory.Recurrences.LucasSequenceDivisibilityLucasUTwoMulDivIsLucasPseudoprimeOfQEqOneOrNegOne

/-! # Frobenius tests for Lucas quotients with prime and composite input indices -/

namespace MathlibExtTest.NumberTheory.Recurrences

open MetaMathlibExt LucasSequenceDivisibilityLucasUTwoMulDivIsLucasPseudoprimeOfQEqOneOrNegOne

-- For Q = -1 the congruence modulo six alone does not suffice: (13/5) = -1.
example : ¬ IsLucasFrobeniusPseudoprime ⟨3, -1, by decide⟩ 14279 := by
  have h := lucasU_two_mul_div_isLucasFrobeniusPseudoprime_iff
    ⟨3, -1, by decide⟩ (nondegenerate_of_positive_discriminant _ (by decide) (by decide))
    (Or.inr rfl) 5 (by decide) (Or.inl ⟨by norm_num, by decide⟩)
    (by decide) (fun _ => by decide) (Or.inl (by decide))
  have hi := h.2.2.1 (by decide) rfl
  have hj : jacobiSym ((3 : ℤ) ^ 2 - 4 * (-1)) 5 = -1 := by norm_num
  intro hf
  have he := (hi.mp (by convert hf using 1; decide)).2
  exact (by decide : (-1 : ℤ) ≠ 1) (hj.symm.trans he)

-- For Q = 1 the negative Jacobi symbol is allowed, including for negative P.
example : IsLucasFrobeniusPseudoprime ⟨-5, 1, by decide⟩ 40725847564511 := by
  have h := lucasU_two_mul_div_isLucasFrobeniusPseudoprime_iff
    ⟨-5, 1, by decide⟩ (nondegenerate_of_positive_discriminant _ (by decide) (by decide))
    (Or.inl rfl) 11 (by decide) (Or.inl ⟨by norm_num, by decide⟩)
    (by decide) (fun _ => by decide) (Or.inl (by decide))
  have hj : jacobiSym ((-5 : ℤ) ^ 2 - 4 * 1) 11 = -1 := by norm_num
  have hc : (11 : ℤ) ≡ jacobiSym ((-5 : ℤ) ^ 2 - 4 * 1) 11 [ZMOD 6] := by rw [hj]; decide
  convert (h.2.2.2.1 (by decide) rfl).mpr hc using 1
  decide

-- Even P, with a composite Lucas pseudoprime as input.
example : IsLucasFrobeniusPseudoprime ⟨4, -1, by decide⟩ 10783446409 := by
  have h := lucasU_two_mul_div_isLucasFrobeniusPseudoprime_iff
    ⟨4, -1, by decide⟩ (nondegenerate_of_positive_discriminant _ (by decide) (by decide))
    (Or.inr rfl) 9 (by decide) (Or.inr lucas_pseudoprime_nine)
    (by decide) (fun hp => ((by decide : ¬ Odd (4 : ℤ)) hp).elim) (Or.inr ⟨by decide, rfl⟩)
  have hj : jacobiSym ((4 : ℤ) ^ 2 - 4 * (-1)) 9 = 1 := by norm_num
  have hc : (9 : ℤ) ≡ jacobiSym ((4 : ℤ) ^ 2 - 4 * (-1)) 9 [ZMOD 4] := by rw [hj]; decide
  convert (h.2.2.2.2 (by decide) rfl).mpr ⟨hc, hj⟩ using 1
  decide

end MathlibExtTest.NumberTheory.Recurrences
