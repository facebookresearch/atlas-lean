/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityLucasUStrongFrobeniusOfQEqOneOrNegOne
import Mathlib.Tactic.Linarith

/-! # Tests for strong Lucas and Frobenius pseudoprimes with unit second parameter -/

namespace MathlibExtTest.NumberTheory.Recurrences

open MetaMathlibExt

private theorem positive_discr_pair (L : LucasSequenceParams) (hp : L.p ≠ 0)
    (hd : 0 < L.p ^ 2 - 4 * L.q) : IsNondegenerateLucasPair L.p L.q := by
  refine ⟨L.q_ne_zero, fun a b hs hm hf => ?_⟩
  obtain h | ⟨r, _, h | h | h | h | h⟩ :=
    lucas_degenerate_cases L.p L.q a b hs hm (lucasU L) (lucasV L)
      ⟨rfl, rfl, lucasU_add_two L⟩ rfl rfl (lucasV_add_two L) (.inr hf)
  · exact L.q_ne_zero h.1
  · exact hd.ne' h.2.2.2
  · exact hp h.2.1
  all_goals nlinarith [h.2.2.2, sq_nonneg r]

-- At a negative odd parameter, the seventh term is still positive.
example :
    0 < (-3 : ℤ) ^ 2 - 4 ∧ Int.gcd 377 (-15) = 1 ∧ ¬ (3 : ℤ) ∣ 377 ∧
      IsStrongLucasPseudoprime ⟨-3, 1, by decide⟩ 377 ∧
      IsLucasFrobeniusPseudoprime ⟨-3, 1, by decide⟩ 377 := by
  let L : LucasSequenceParams := ⟨-3, 1, by decide⟩
  obtain ⟨hd, hg, h3, h⟩ := lucasU_strong_frobenius_of_q_eq_one_or_neg_one L
    (positive_discr_pair L (by decide) (by decide)) (.inl rfl) 7 (by decide)
    (.inl ⟨by norm_num, by decide⟩) (by decide) (fun _ => by decide)
  have ho : Odd L.p := by decide
  have ht : lucasU L 7 = 377 := by decide
  rw [ht] at hg h3 h
  exact ⟨hd, hg, h3 ho, h (fun _ he => absurd he (by decide)) (.inl ho)⟩

example : IsStrongLucasPseudoprime ⟨2, -1, by decide⟩ 169 ∧
    IsLucasFrobeniusPseudoprime ⟨2, -1, by decide⟩ 169 := by
  let L : LucasSequenceParams := ⟨2, -1, by decide⟩
  have h := lucasU_strong_frobenius_of_q_eq_one_or_neg_one L
    (positive_discr_pair L (by decide) (by decide)) (.inr rfl) 7 (by decide)
    (.inl ⟨by norm_num, by decide⟩) (by decide) (fun _ => by decide)
  have ht : (lucasU L 7).natAbs = 169 := by decide
  rw [ht] at h
  exact h.2.2.2 (fun _ _ => by norm_num) (.inr ⟨by decide, rfl⟩)

example : IsStrongLucasPseudoprime ⟨4, -1, by decide⟩ 98209 ∧
    IsLucasFrobeniusPseudoprime ⟨4, -1, by decide⟩ 98209 := by
  let L : LucasSequenceParams := ⟨4, -1, by decide⟩
  have hm : IsLucasPseudoprimeSecondKind L 9 := by
    refine ⟨by decide, by decide, by norm_num, by decide, ?_⟩
    norm_num [L, lucasU, Int.ModEq]
  have h := lucasU_strong_frobenius_of_q_eq_one_or_neg_one L
    (positive_discr_pair L (by decide) (by decide)) (.inr rfl) 9 (by decide)
    (.inr hm) (by decide) (fun ho => absurd ho (by decide))
  have ht : (lucasU L 9).natAbs = 98209 := by decide
  rw [ht] at h
  exact h.2.2.2 (fun hp => absurd hp (by norm_num)) (.inr ⟨by decide, rfl⟩)

end MathlibExtTest.NumberTheory.Recurrences
