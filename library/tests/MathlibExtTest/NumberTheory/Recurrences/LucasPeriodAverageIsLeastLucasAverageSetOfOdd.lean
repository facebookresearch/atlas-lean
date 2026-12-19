/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageIsLeastLucasAverageSetOfOdd
import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageThree

/-! # Tests for odd moduli in the average set when `P ≡ 2` and `Q ≡ 1` -/

namespace MathlibExtTest.NumberTheory.Recurrences.LucasPeriodAverageIsLeastLucasAverageSetOfOdd

open MetaMathlibExt

/-- The parameters `(P, Q) = (17, 31)`: `P ≡ 2` and `Q ≡ 1` modulo `3` and `5`, and
`P - Q - 1 = -15`. -/
private def params : LucasSequenceParams := ⟨17, 31, by decide⟩

-- The roots of `x ^ 2 - 17 x + 31` are real, distinct and of different absolute values, so their
-- quotient is not a root of unity.
private theorem nondegenerate : IsNondegenerateLucasPair params.p params.q := by
  refine ⟨by decide, fun α β hsum hprod hfin => ?_⟩
  change α + β = ((17 : ℤ) : ℂ) at hsum
  change α * β = ((31 : ℤ) : ℂ) at hprod
  push_cast at hsum hprod
  obtain ⟨k, hk, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  have hβ : β ≠ 0 := by
    rintro rfl
    norm_num at hprod
  have hα : α = α / β * β := (div_mul_cancel₀ α hβ).symm
  generalize α / β = ζ at hα hpow
  subst hα
  have hnorm : ‖ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hpow hk.ne'
  have hq : 31 * (1 + ζ) ^ 2 = 289 * ζ := by
    linear_combination (-(1 + ζ) ^ 2) * hprod + ζ * (β * (1 + ζ) + 17) * hsum
  have hre := congrArg Complex.re hq
  have him := congrArg Complex.im hq
  have hn : ζ.re * ζ.re + ζ.im * ζ.im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hnorm, one_pow]
  simp [sq] at hre him
  nlinarith [sq_nonneg ζ.re, sq_nonneg ζ.im, sq_nonneg (ζ.re - 1)]

private theorem prime_dvd_45 {ℓ : ℕ} (hℓ : ℓ.Prime) (h : ℓ ∣ 45) : ℓ = 3 ∨ ℓ = 5 := by
  rcases (Nat.Prime.dvd_mul hℓ).mp (show ℓ ∣ 3 ^ 2 * 5 from h) with h3 | h5
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_three).mp (hℓ.dvd_of_dvd_pow h3))
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_five).mp h5)

private theorem main :
    (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ 45 → (ℓ : ℤ) ∣ params.p ^ 2 - 4 * params.q) ∧
    IsLeast {x | 45 ∣ x ∧ x ∈ lucasAverageSet params} 45 ∧
    IsLeast {x | 45 ∣ x ∧ x ∈ lucasPeriodSet params} 45 ∧
    lucasAllAveragesIntegral params 45 := by
  refine isLeast_lucasAverageSet_of_odd params nondegenerate (by decide) 45 (by decide)
    (by decide) fun ℓ hℓ hdvd => ?_
  rcases prime_dvd_45 hℓ hdvd with rfl | rfl <;> decide

-- The discriminant `17 ^ 2 - 4 * 31 = 165 = 3 * 5 * 11` is divisible by both prime factors.
example : (3 : ℤ) ∣ params.p ^ 2 - 4 * params.q ∧ (5 : ℤ) ∣ params.p ^ 2 - 4 * params.q :=
  ⟨main.1 3 Nat.prime_three (by decide), main.1 5 Nat.prime_five (by decide)⟩

-- The modulus `45 = 3 ^ 2 * 5` has a repeated prime factor and two distinct ones, and it lies
-- in both the average set and the period set.
example : 45 ∈ lucasAverageSet params ∧ 45 ∈ lucasPeriodSet params :=
  ⟨main.2.1.1.2, main.2.2.1.1.2⟩

-- Every member of the period set or of the average set divisible by `45` is at least `45`.
example (x : ℕ) (hx : 45 ∣ x) (hmem : x ∈ lucasPeriodSet params) : 45 ≤ x :=
  main.2.2.1.2 ⟨hx, hmem⟩

example (x : ℕ) (hx : 45 ∣ x) (hmem : x ∈ lucasAverageSet params) : 45 ≤ x :=
  main.2.1.2 ⟨hx, hmem⟩

-- Hence the period of `U(17, 31)` modulo `45` divides `45`, and the pair `(U_45, U_46)`
-- returns to `(0, 1)` modulo `45`.
example : (45 : ℤ) ∣ lucasU params 45 ∧ (45 : ℤ) ∣ lucasU params 46 - 1 :=
  (lucasUPeriod_dvd_iff params 45 45).mp main.2.2.1.1.2.2.2

-- The integral average applies to the companion sequence `V(17, 31)`, which starts `2, 17`.
example : (45 : ℤ) ∣ ∑ i ∈ Finset.Icc 1 45, lucasV params i :=
  main.2.2.2 _ fun _ => rfl

-- Oddness matters: for `(P, Q) = (2, 5)` and `n = 2`, `P ≡ 2` and `Q ≡ 1` modulo `2`, but
-- `U_1 + U_2 = 1 + 2 = 3` is odd, so `2` is not in the average set.
example : ¬ (2 : ℤ) ∣ ∑ i ∈ Finset.Icc 1 2, lucasU ⟨2, 5, by decide⟩ i := by decide

end MathlibExtTest.NumberTheory.Recurrences.LucasPeriodAverageIsLeastLucasAverageSetOfOdd
