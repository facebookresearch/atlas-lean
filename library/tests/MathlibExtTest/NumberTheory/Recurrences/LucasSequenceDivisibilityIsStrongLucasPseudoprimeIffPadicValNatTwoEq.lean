/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityIsStrongLucasPseudoprimeIffPadicValNatTwoEq
import MathlibExt.NumberTheory.Recurrences.LucasDoublingDivisibility
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-! # Tests for strong Lucas pseudoprimes via the $2$-adic valuation of ranks

The examples apply `MetaMathlibExt.isStrongLucasPseudoprime_iff_padicValNat_two_eq` to two
nondegenerate pairs with positive discriminant.

* For `(P, Q) = (7, 2)` and `N = 45 = 3² · 5`, the prime ranks are `ρ(3) = ρ(5) = 4`. The first
  conjunct gives `ρ(9) = ρ(3) = 4`, and the reverse implication shows that `45` is a strong
  Lucas pseudoprime.
* For `(P, Q) = (2, -1)` and `N = 35 = 5 · 7`, the prime ranks are `ρ(5) = 3` and `ρ(7) = 6`,
  with different `2`-adic valuations, so the forward implication shows that `35` is not a strong
  Lucas pseudoprime.

## References

* Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*,
  INTEGERS 25 (2025), Article A107, Theorem 3.14.
-/

namespace MathlibExtTest.NumberTheory.Recurrences

namespace LucasSequenceDivisibilityIsStrongLucasPseudoprimeIffPadicValNatTwoEq

open MetaMathlibExt

local notation "L₁" => (⟨7, 2, by decide⟩ : LucasSequenceParams)

local notation "L₂" => (⟨2, -1, by decide⟩ : LucasSequenceParams)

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

private theorem rank_eq_of_dvd (L : LucasSequenceParams) (m r : ℕ) (hr : 0 < r)
    (hU : (m : ℤ) ∣ lucasU L r) (hsmall : ∀ j, 0 < j → j < r → ¬ (m : ℤ) ∣ lucasU L j) :
    lucasRankOfAppearance L m = r := by
  have hs := lucasRankOfAppearance_spec L ⟨r, hr, hU⟩
  apply le_antisymm (lucasRankOfAppearance_le_of_dvd _ hr hU)
  by_contra! hlt
  exact hsmall _ hs.1 hlt hs.2

/-! ### The pair `(7, 2)` and `N = 45` -/

private theorem rank₁_three : lucasRankOfAppearance L₁ 3 = 4 := by
  apply rank_eq_of_dvd _ _ _ (by decide) (by decide)
  intro j hj0 hj
  interval_cases j <;> decide

private theorem rank₁_five : lucasRankOfAppearance L₁ 5 = 4 := by
  apply rank_eq_of_dvd _ _ _ (by decide) (by decide)
  intro j hj0 hj
  interval_cases j <;> decide

private theorem index₁ : lucasPseudoprimeIndex L₁ 45 = 44 := by
  have hj : jacobiSym ((7 : ℤ) ^ 2 - 4 * 2) 45 = 1 := by norm_num
  simp only [lucasPseudoprimeIndex, hj]
  decide

private theorem pseudoprime₁ : IsLucasPseudoprime L₁ 45 := by
  refine ⟨by decide, by norm_num, by norm_num, by decide, ?_⟩
  rw [index₁]
  exact (show (45 : ℤ) ∣ lucasU L₁ 4 by decide).trans
    ((lucasU_two_mul_and_lucasU_dvd _).2.2 4 44 (by norm_num))

private theorem primeFactors_fortyFive : (45 : ℕ).primeFactors = {3, 5} := by
  rw [show (45 : ℕ) = 3 ^ 2 * 5 by norm_num,
    Nat.primeFactors_mul (by norm_num : (3 ^ 2 : ℕ) ≠ 0) (by norm_num : (5 : ℕ) ≠ 0),
    Nat.primeFactors_prime_pow (by norm_num : 2 ≠ 0) (by norm_num : Nat.Prime 3),
    (by norm_num : Nat.Prime 5).primeFactors]
  decide

private theorem factorization_fortyFive : (45 : ℕ).factorization 3 = 2 := by
  rw [show (45 : ℕ) = 3 ^ 2 * 5 by norm_num,
    Nat.factorization_mul (by norm_num : (3 ^ 2 : ℕ) ≠ 0) (by norm_num : (5 : ℕ) ≠ 0),
    Finsupp.add_apply, (by norm_num : Nat.Prime 3).factorization_pow,
    (by norm_num : Nat.Prime 5).factorization]
  simp

private theorem nondegenerate₁ : IsNondegenerateLucasPair 7 2 :=
  nondegenerate_of_positive_discriminant L₁ (by decide) (by decide)

/-- The first conjunct: the rank of `9 = 3²`, the exact power of `3` in `45`, is `ρ(3) = 4`. -/
example : lucasRankOfAppearance L₁ 9 = 4 := by
  have h := (isStrongLucasPseudoprime_iff_padicValNat_two_eq L₁ nondegenerate₁ 45 pseudoprime₁
    (by decide)).1 3 (by rw [primeFactors_fortyFive]; decide)
  rwa [factorization_fortyFive, show (3 : ℕ) ^ 2 = 9 by norm_num, rank₁_three] at h

/-- The reverse implication: equal `2`-adic valuations of `ρ(3)` and `ρ(5)` make `45` strong. -/
example : IsStrongLucasPseudoprime L₁ 45 := by
  apply (isStrongLucasPseudoprime_iff_padicValNat_two_eq L₁ nondegenerate₁ 45 pseudoprime₁
    (by decide)).2.mpr
  rw [primeFactors_fortyFive]
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, rank₁_three,
    rank₁_five, and_self]

/-! ### The pair `(2, -1)` and `N = 35` -/

private theorem rank₂_five : lucasRankOfAppearance L₂ 5 = 3 := by
  apply rank_eq_of_dvd _ _ _ (by decide) (by decide)
  intro j hj0 hj
  interval_cases j <;> decide

private theorem rank₂_seven : lucasRankOfAppearance L₂ 7 = 6 := by
  apply rank_eq_of_dvd _ _ _ (by decide) (by decide)
  intro j hj0 hj
  interval_cases j <;> decide

private theorem index₂ : lucasPseudoprimeIndex L₂ 35 = 36 := by
  have hj : jacobiSym ((2 : ℤ) ^ 2 - 4 * -1) 35 = -1 := by norm_num
  simp only [lucasPseudoprimeIndex, hj]
  decide

private theorem pseudoprime₂ : IsLucasPseudoprime L₂ 35 := by
  refine ⟨by decide, by norm_num, by norm_num, by decide, ?_⟩
  rw [index₂]
  exact (show (35 : ℤ) ∣ lucasU L₂ 6 by decide).trans
    ((lucasU_two_mul_and_lucasU_dvd _).2.2 6 36 (by norm_num))

private theorem primeFactors_thirtyFive : (35 : ℕ).primeFactors = {5, 7} := by
  rw [show (35 : ℕ) = 5 * 7 by norm_num,
    Nat.primeFactors_mul (by norm_num : (5 : ℕ) ≠ 0) (by norm_num : (7 : ℕ) ≠ 0),
    (by norm_num : Nat.Prime 5).primeFactors, (by norm_num : Nat.Prime 7).primeFactors]
  decide

private theorem padicValNat_two_three : padicValNat 2 3 = 0 := by
  rw [Nat.padicValNat_def]
  exact multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)

private theorem padicValNat_two_six : padicValNat 2 6 = 1 := by
  rw [Nat.padicValNat_def]
  exact multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)

/-- The forward implication: `ν₂(ρ(5)) = 0` and `ν₂(ρ(7)) = 1` differ, so `35` is not strong. -/
example : ¬ IsStrongLucasPseudoprime L₂ 35 := by
  intro h
  have hv := (isStrongLucasPseudoprime_iff_padicValNat_two_eq L₂
    (nondegenerate_of_positive_discriminant L₂ (by decide) (by decide)) 35 pseudoprime₂
    (by decide)).2.mp h 5 (by rw [primeFactors_thirtyFive]; decide) 7
    (by rw [primeFactors_thirtyFive]; decide)
  rw [rank₂_five, rank₂_seven, padicValNat_two_three, padicValNat_two_six] at hv
  exact absurd hv (by decide)

end LucasSequenceDivisibilityIsStrongLucasPseudoprimeIffPadicValNatTwoEq

end MathlibExtTest.NumberTheory.Recurrences
