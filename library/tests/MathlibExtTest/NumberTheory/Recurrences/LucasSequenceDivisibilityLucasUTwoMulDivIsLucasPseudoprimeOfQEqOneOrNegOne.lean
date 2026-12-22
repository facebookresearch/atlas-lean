/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.Prime
public import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityLucasUTwoMulDivIsLucasPseudoprimeOfQEqOneOrNegOne
import MathlibExt.NumberTheory.Recurrences.DegenerateLucasParameters

/-! # Tests for Lucas pseudoprime candidates with unit second parameter

Concrete prime and composite inputs exercise both signs of `Q`, both parities of `P`,
negation of `P`, and the unconditional conclusions when `P` is even and `Q = 1`.

Source: Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*,
INTEGERS 25 (2025), Article A107, Theorem 6.6.
-/

namespace MathlibExtTest.NumberTheory.Recurrences
namespace LucasSequenceDivisibilityLucasUTwoMulDivIsLucasPseudoprimeOfQEqOneOrNegOne

open MetaMathlibExt

/-- Lucas parameters with nonzero first parameter and positive discriminant are nondegenerate. -/
public theorem nondegenerate_of_positive_discriminant (L : LucasSequenceParams)
    (hP : L.p ≠ 0) (hD : 0 < L.p ^ 2 - 4 * L.q) :
    IsNondegenerateLucasPair L.p L.q := by
  refine ⟨L.q_ne_zero, fun α β hsum hprod hfin => ?_⟩
  have hu : IsLucasSequenceFirstKind L.p L.q (lucasU L) :=
    ⟨rfl, rfl, lucasU_add_two L⟩
  have h := lucas_degenerate_cases L.p L.q α β hsum hprod (lucasU L) (lucasV L)
    hu rfl rfl (fun _ => rfl) (Or.inr hfin)
  rcases h with ⟨hq, _⟩ | ⟨M, _, h⟩
  · exact L.q_ne_zero hq
  · rcases h with ⟨_, _, _, hd⟩ | ⟨_, hp, _⟩ | ⟨_, _, _, hd⟩ |
      ⟨_, _, _, hd⟩ | ⟨_, _, _, hd⟩
    · omega
    · exact hP hp
    · nlinarith [sq_nonneg M]
    · nlinarith [sq_nonneg M]
    · nlinarith [sq_nonneg M]

/-- The composite input `9` passes the Lucas test for `(4, -1)`. -/
public theorem lucas_pseudoprime_nine : IsLucasPseudoprime ⟨4, -1, by decide⟩ 9 := by
  have hj : jacobiSym ((4 : ℤ) ^ 2 - 4 * (-1)) 9 = 1 := by norm_num
  refine ⟨by decide, by norm_num, by norm_num, by decide, ?_⟩
  simp only [lucasPseudoprimeIndex, hj]
  decide

example : IsLucasPseudoprime ⟨3, 1, by decide⟩ 105937 := by
  have h := lucasU_two_mul_div_isLucasPseudoprime_of_q_eq_one_or_neg_one
    ⟨3, 1, by decide⟩ (nondegenerate_of_positive_discriminant _ (by norm_num) (by norm_num))
    (Or.inl rfl) 7 (by norm_num) (Or.inl ⟨by norm_num, by decide⟩)
    (by decide) (fun _ => by decide)
  have hp : Odd (3 : ℤ) := by decide
  convert h.2.2.2 (Or.inl hp) using 1
  decide

example : IsLucasPseudoprime ⟨3, -1, by decide⟩ 14279 := by
  have h := lucasU_two_mul_div_isLucasPseudoprime_of_q_eq_one_or_neg_one
    ⟨3, -1, by decide⟩ (nondegenerate_of_positive_discriminant _ (by norm_num) (by norm_num))
    (Or.inr rfl) 5 (by norm_num) (Or.inl ⟨by norm_num, by decide⟩)
    (by decide) (fun _ => by decide)
  have hp : Odd (3 : ℤ) := by decide
  convert h.2.2.2 (Or.inl hp) using 1
  decide

example : IsLucasPseudoprime ⟨2, -1, by decide⟩ 40391 := by
  have h := lucasU_two_mul_div_isLucasPseudoprime_of_q_eq_one_or_neg_one
    ⟨2, -1, by decide⟩ (nondegenerate_of_positive_discriminant _ (by norm_num) (by norm_num))
    (Or.inr rfl) 7 (by norm_num) (Or.inl ⟨by norm_num, by decide⟩)
    (by decide) (fun hp => ((by decide : ¬ Odd (2 : ℤ)) hp).elim)
  have hp : Even (2 : ℤ) := by decide
  convert h.2.2.2 (Or.inr ⟨hp, rfl⟩) using 1
  decide

example : IsLucasPseudoprime ⟨4, -1, by decide⟩ 10783446409 := by
  have h := lucasU_two_mul_div_isLucasPseudoprime_of_q_eq_one_or_neg_one
    ⟨4, -1, by decide⟩ (nondegenerate_of_positive_discriminant _ (by norm_num) (by norm_num))
    (Or.inr rfl) 9 (by norm_num) (Or.inr lucas_pseudoprime_nine)
    (by decide) (fun hp => ((by decide : ¬ Odd (4 : ℤ)) hp).elim)
  have hp : Even (4 : ℤ) := by decide
  convert h.2.2.2 (Or.inr ⟨hp, rfl⟩) using 1
  decide

example : IsLucasPseudoprime ⟨-3, 1, by decide⟩ 105937 := by
  have h := lucasU_two_mul_div_isLucasPseudoprime_of_q_eq_one_or_neg_one
    ⟨-3, 1, by decide⟩ (nondegenerate_of_positive_discriminant _ (by norm_num) (by norm_num))
    (Or.inl rfl) 7 (by norm_num) (Or.inl ⟨by norm_num, by decide⟩)
    (by decide) (fun _ => by decide)
  have hp : Odd (-3 : ℤ) := by decide
  convert h.2.2.2 (Or.inl hp) using 1
  decide

example : 0 < (4 : ℤ) ^ 2 - 4 * 1 ∧ Int.gcd (7338631 : ℤ) (4 * ((4 : ℤ) ^ 2 - 4 * 1)) = 1 := by
  have h := lucasU_two_mul_div_isLucasPseudoprime_of_q_eq_one_or_neg_one
    ⟨4, 1, by decide⟩ (nondegenerate_of_positive_discriminant _ (by norm_num) (by norm_num))
    (Or.inl rfl) 7 (by norm_num) (Or.inl ⟨by norm_num, by decide⟩)
    (by decide) (fun hp => ((by decide : ¬ Odd (4 : ℤ)) hp).elim)
  refine ⟨h.1, ?_⟩
  convert h.2.1 using 1
  decide

end LucasSequenceDivisibilityLucasUTwoMulDivIsLucasPseudoprimeOfQEqOneOrNegOne
end MathlibExtTest.NumberTheory.Recurrences
