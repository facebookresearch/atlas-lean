/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityInfiniteStrongFrobeniusPseudoprimesTwoPrimes

/-! # Tests for strong Lucas and Frobenius pseudoprimes with two prime factors -/

namespace MathlibExtTest.NumberTheory.Recurrences

open MetaMathlibExt

private theorem nondegenerate (L : LucasSequenceParams) (hp : L.p ≠ 0)
    (hD : 0 < L.p ^ 2 - 4 * L.q) : IsNondegenerateLucasPair L.p L.q := by
  refine ⟨L.q_ne_zero, ?_⟩
  intro α β hsum hprod hfin
  have h := lucas_degenerate_cases L.p L.q α β hsum hprod (lucasU L) (lucasV L)
    ⟨rfl, rfl, fun _ ↦ rfl⟩ rfl rfl (fun _ ↦ rfl) (Or.inr hfin)
  rcases h with h | ⟨M, _, h | h | h | h | h⟩
  · exact L.q_ne_zero h.1
  · linarith [h.2.2.2]
  · exact hp h.2.1
  · nlinarith [h.2.2.2, sq_nonneg M]
  · nlinarith [h.2.2.2, sq_nonneg M]
  · nlinarith [h.2.2.2, sq_nonneg M]

private def positiveQ : LucasSequenceParams := ⟨6, 1, by decide⟩

private def negativeQ : LucasSequenceParams := ⟨3, -1, by decide⟩

private theorem products_above (L : LucasSequenceParams) (hL : IsNondegenerateLucasPair L.p L.q)
    (hQ : L.q = 1 ∨ L.q = -1) (B : ℕ) :
    ∃ p q : ℕ, B < p * q ∧ p.Prime ∧ q.Prime ∧ p ≠ q ∧ Odd p ∧ Odd q ∧
      IsStrongLucasPseudoprime L (p * q) ∧ IsLucasFrobeniusPseudoprime L (p * q) := by
  obtain ⟨N, hN, hB⟩ := Set.infinite_iff_exists_gt.mp
    (infinite_strong_frobenius_pseudoprimes_two_primes L hL hQ) B
  obtain ⟨⟨p, q, hp, hq, hpq, hpo, hqo, rfl⟩, hStrong, hFrob⟩ := hN
  exact ⟨p, q, hB, hp, hq, hpq, hpo, hqo, hStrong, hFrob⟩

example (B : ℕ) :
    ∃ p q : ℕ, B < p * q ∧ p.Prime ∧ q.Prime ∧ p ≠ q ∧ Odd p ∧ Odd q ∧
      IsStrongLucasPseudoprime positiveQ (p * q) ∧ IsLucasFrobeniusPseudoprime positiveQ (p * q) :=
  products_above positiveQ (nondegenerate _ (by decide) (by decide)) (Or.inl rfl) B

example (B : ℕ) :
    ∃ p q : ℕ, B < p * q ∧ p.Prime ∧ q.Prime ∧ p ≠ q ∧ Odd p ∧ Odd q ∧
      IsStrongLucasPseudoprime negativeQ (p * q) ∧ IsLucasFrobeniusPseudoprime negativeQ (p * q) :=
  products_above negativeQ (nondegenerate _ (by decide) (by decide)) (Or.inr rfl) B

-- The first-kind divisibility branch for the product 5 · 7.
example : IsStrongLucasPseudoprime positiveQ 35 := by
  have hj : jacobiSym ((6 : ℤ) ^ 2 - 4 * 1) 35 = -1 := by norm_num
  refine ⟨by decide, by decide, by norm_num, by decide, 2, 9, by decide, ?_,
    Or.inl (by decide)⟩
  change ((35 : ℤ) - jacobiSym ((6 : ℤ) ^ 2 - 4 * 1) 35).toNat = _
  rw [hj]
  decide

-- The companion divisibility branch for the product 7 · 17.
example : IsStrongLucasPseudoprime negativeQ 119 := by
  have hj : jacobiSym ((3 : ℤ) ^ 2 - 4 * -1) 119 = -1 := by norm_num
  refine ⟨by decide, by decide, by norm_num, by decide, 3, 15, by decide, ?_,
    Or.inr ⟨2, by decide, by decide +kernel⟩⟩
  change ((119 : ℤ) - jacobiSym ((3 : ℤ) ^ 2 - 4 * -1) 119).toNat = _
  rw [hj]
  decide

end MathlibExtTest.NumberTheory.Recurrences
