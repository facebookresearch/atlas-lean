/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityIsSuperPseudoprimeOfLucasRankOfAppearanceEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import MathlibExt.NumberTheory.Recurrences.DegenerateLucasParameters

/-! # Tests for equal-rank super Lucas pseudoprimes

## Main results

The examples apply `MetaMathlibExt.isSuperPseudoprime_of_lucasRankOfAppearance_eq`
to nondegenerate pairs with verified prime and prime-square ranks. They cover odd rank
with parameters `(24, 1)` and modulus `25`, even rank with `(4, -1)` and modulus `9`,
and the strong conclusion for `(7, 2)` and modulus `9`. The distinct primes in
`575 = 5² · 23` exercise the common-rank hypothesis and the proper composite divisors.

## References

* Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*,
  INTEGERS 25 (2025), Article A107, Theorem 3.17.
-/

namespace MathlibExtTest.NumberTheory.Recurrences

namespace LucasSequenceDivisibilityIsSuperPseudoprimeOfLucasRankOfAppearanceEq

open MetaMathlibExt
private theorem nondegenerate_of_positive_discriminant (L : LucasSequenceParams)
    (hp : L.p ≠ 0) (hD : 0 < L.p ^ 2 - 4 * L.q) : IsNondegenerateLucasPair L.p L.q := by
  refine ⟨L.q_ne_zero, ?_⟩
  intro α β hsum hprod hfin
  have h := lucas_degenerate_cases L.p L.q α β hsum hprod (lucasU L) (lucasV L)
    ⟨rfl, rfl, fun _ => rfl⟩ rfl rfl (fun _ => rfl) (Or.inr hfin)
  rcases h with h | ⟨M, _, h | h | h | h | h⟩
  · exact L.q_ne_zero h.1
  · linarith [h.2.2.2]
  · exact hp h.2.1
  · nlinarith [h.2.2.2, sq_nonneg M]
  · nlinarith [h.2.2.2, sq_nonneg M]
  · nlinarith [h.2.2.2, sq_nonneg M]
private theorem rank_twentyfour_one (m : ℕ) (hm : m = 5 ∨ m = 23 ∨ m = 25) :
    lucasRankOfAppearance ⟨24, 1, by decide⟩ m = 3 := by
  have hU : (m : ℤ) ∣ lucasU ⟨24, 1, by decide⟩ 3 := by
    rcases hm with rfl | rfl | rfl <;> decide
  have hspec := lucasRankOfAppearance_spec ⟨24, 1, by decide⟩ ⟨3, by decide, hU⟩
  apply le_antisymm (lucasRankOfAppearance_le_of_dvd _ (by decide) hU)
  by_contra! hlt
  have hcases : lucasRankOfAppearance ⟨24, 1, by decide⟩ m = 1 ∨
      lucasRankOfAppearance ⟨24, 1, by decide⟩ m = 2 := by omega
  rcases hcases with h | h <;> rw [h] at hspec <;>
    rcases hm with rfl | rfl | rfl <;> norm_num [lucasU] at hspec
private theorem rank_even (L : LucasSequenceParams) (m : ℕ)
    (hU : (m : ℤ) ∣ lucasU L 4)
    (hsmall : ∀ j ∈ Finset.Icc 1 3, ¬ (m : ℤ) ∣ lucasU L j) :
    lucasRankOfAppearance L m = 4 := by
  have hs := lucasRankOfAppearance_spec L ⟨4, by decide, hU⟩
  apply le_antisymm (lucasRankOfAppearance_le_of_dvd _ (by decide) hU)
  by_contra! hlt
  exact hsmall _ (by simp; omega) hs.2
private theorem square_rank_hypotheses (L : LucasSequenceParams) (p : ℕ) (hp : p.Prime)
    (h : lucasRankOfAppearance L (p ^ 2) = lucasRankOfAppearance L p) :
    ∀ a ∈ (p ^ 2).primeFactors, ∀ b ∈ (p ^ 2).primeFactors,
      lucasRankOfAppearance L (a ^ (p ^ 2).factorization a) = lucasRankOfAppearance L a ∧
        lucasRankOfAppearance L a = lucasRankOfAppearance L b := by
  intro a ha b hb
  rw [Nat.primeFactors_prime_pow (by decide : 2 ≠ 0) hp] at ha hb
  simp only [Finset.mem_singleton] at ha hb
  subst a
  subst b
  simpa only [Nat.factorization_pow_self hp, and_true] using h
private theorem rank_four_neg_one (m : ℕ) (hm : m = 3 ∨ m = 9) :
    lucasRankOfAppearance ⟨4, -1, by decide⟩ m = 4 := by
  apply rank_even
  · rcases hm with rfl | rfl <;> decide
  · intro j hj
    have hcases : j = 1 ∨ j = 2 ∨ j = 3 := by simp only [Finset.mem_Icc] at hj; omega
    rcases hm with rfl | rfl <;> rcases hcases with rfl | rfl | rfl <;> decide
private theorem rank_seven_two (m : ℕ) (hm : m = 3 ∨ m = 9) :
    lucasRankOfAppearance ⟨7, 2, by decide⟩ m = 4 := by
  apply rank_even
  · rcases hm with rfl | rfl <;> decide
  · intro j hj
    have hcases : j = 1 ∨ j = 2 ∨ j = 3 := by simp only [Finset.mem_Icc] at hj; omega
    rcases hm with rfl | rfl <;> rcases hcases with rfl | rfl | rfl <;> decide
example : IsSuperPseudoprime ⟨24, 1, by decide⟩
      (IsStrongLucasPseudoprime ⟨24, 1, by decide⟩) 25 ∧
    IsSuperPseudoprime ⟨24, 1, by decide⟩
      (IsLucasFrobeniusPseudoprime ⟨24, 1, by decide⟩) 25 := by
  have hL := nondegenerate_of_positive_discriminant ⟨24, 1, by decide⟩ (by decide) (by decide)
  have hr := (rank_twentyfour_one 25 (Or.inr (Or.inr rfl))).trans
    (rank_twentyfour_one 5 (Or.inl rfl)).symm
  have h := isSuperPseudoprime_of_lucasRankOfAppearance_eq ⟨24, 1, by decide⟩ hL
    (5 ^ 2) (by decide) (by norm_num) (by norm_num) (by decide)
    (square_rank_hypotheses _ 5 (by decide) hr)
  exact ⟨h.1, h.2 (Or.inl rfl)⟩
example : IsSuperPseudoprime ⟨4, -1, by decide⟩
      (IsStrongLucasPseudoprime ⟨4, -1, by decide⟩) 9 ∧
    IsSuperPseudoprime ⟨4, -1, by decide⟩
      (IsLucasFrobeniusPseudoprime ⟨4, -1, by decide⟩) 9 := by
  have hL := nondegenerate_of_positive_discriminant ⟨4, -1, by decide⟩ (by decide) (by decide)
  have hr := (rank_four_neg_one 9 (Or.inr rfl)).trans
    (rank_four_neg_one 3 (Or.inl rfl)).symm
  have h := isSuperPseudoprime_of_lucasRankOfAppearance_eq ⟨4, -1, by decide⟩ hL
    (3 ^ 2) (by decide) (by norm_num) (by norm_num) (by decide)
    (square_rank_hypotheses _ 3 (by decide) hr)
  exact ⟨h.1, h.2 (Or.inr rfl)⟩
example : IsSuperPseudoprime ⟨7, 2, by decide⟩
    (IsStrongLucasPseudoprime ⟨7, 2, by decide⟩) 9 := by
  have hL := nondegenerate_of_positive_discriminant ⟨7, 2, by decide⟩ (by decide) (by decide)
  have hr := (rank_seven_two 9 (Or.inr rfl)).trans
    (rank_seven_two 3 (Or.inl rfl)).symm
  exact (isSuperPseudoprime_of_lucasRankOfAppearance_eq ⟨7, 2, by decide⟩ hL
    (3 ^ 2) (by decide) (by norm_num) (by norm_num) (by decide)
    (square_rank_hypotheses _ 3 (by decide) hr)).1

example : IsStrongLucasPseudoprime ⟨24, 1, by decide⟩ 25 ∧
    IsStrongLucasPseudoprime ⟨24, 1, by decide⟩ 115 := by
  have hL := nondegenerate_of_positive_discriminant ⟨24, 1, by decide⟩ (by decide) (by decide)
  have h5 : (5 : ℕ).Prime := by decide
  have h23 : (23 : ℕ).Prime := by decide
  have hFactors : (575 : ℕ).primeFactors = {5, 23} := by
    rw [show (575 : ℕ) = 5 ^ 2 * 23 from rfl,
      Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_prime_pow (by decide : 2 ≠ 0) h5, h23.primeFactors]
    decide
  have hfac : (575 : ℕ).factorization = Finsupp.single 5 2 + Finsupp.single 23 1 := by
    rw [show (575 : ℕ) = 5 ^ 2 * 23 from rfl,
      Nat.factorization_mul (by decide) (by decide), h5.factorization_pow, h23.factorization]
  have r5 := rank_twentyfour_one 5 (Or.inl rfl)
  have r23 := rank_twentyfour_one 23 (Or.inr (Or.inl rfl))
  have r25 := rank_twentyfour_one 25 (Or.inr (Or.inr rfl))
  have h := isSuperPseudoprime_of_lucasRankOfAppearance_eq ⟨24, 1, by decide⟩ hL
    575 (by decide) (by norm_num) (by norm_num) (by decide) (by
      intro p hp q hq
      rw [hFactors] at hp hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
        norm_num [hfac, Finsupp.single_apply, r5, r23, r25])
  constructor
  · rcases h.1.2.2.2.2 25 (by decide) (by decide) with hp | hs
    · norm_num at hp
    · exact hs
  · rcases h.1.2.2.2.2 115 (by decide) (by decide) with hp | hs
    · norm_num at hp
    · exact hs

end LucasSequenceDivisibilityIsSuperPseudoprimeOfLucasRankOfAppearanceEq

end MathlibExtTest.NumberTheory.Recurrences
