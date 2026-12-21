/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageLucasUPeriodOfQEqOne
import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverage
import MathlibExt.NumberTheory.LucasSequence
import MathlibExt.NumberTheory.Recurrences.NondegenerateLucasPair

/-!
# Tests for the period dichotomy with `Q = 1`

Corollaries of `MetaMathlibExt.lucasUPeriod_of_q_eq_one`: the period divides twice the
restricted period, the restricted period is at most the period, the prime-power case on the
concrete instance `m = 9 = 3 ^ 2`, and inequality of the two periods over odd prime powers
with even restricted period.
-/

namespace MathlibExtTest.NumberTheory.Recurrences.LucasPeriodAverageLucasUPeriodOfQEqOne

open MetaMathlibExt

/-- The period divides twice the restricted period when `Q = 1`. -/
theorem period_dvd_two_mul_restricted (params : LucasSequenceParams)
    (hq : params.q = 1) (hnd : IsNondegenerateLucasPair params.p params.q) (m : ℕ) (hm : 2 ≤ m) :
    lucasUPeriod params m ∣ 2 * lucasURestrictedPeriod params m := by
  rcases (lucasUPeriod_of_q_eq_one params hq hnd m hm).1 with h | h
  · rw [h]
    exact dvd_mul_left _ _
  · rw [h]

/-- The restricted period is at most the period when `Q = 1`. -/
theorem restricted_le_period (params : LucasSequenceParams)
    (hq : params.q = 1) (hnd : IsNondegenerateLucasPair params.p params.q) (m : ℕ) (hm : 2 ≤ m) :
    lucasURestrictedPeriod params m ≤ lucasUPeriod params m := by
  rcases (lucasUPeriod_of_q_eq_one params hq hnd m hm).1 with h | h
  · omega
  · omega

/-- Prime-power case on `9 = 3 ^ 2`: an even restricted period forces doubling. -/
theorem period_eq_two_mul_nine (params : LucasSequenceParams)
    (hq : params.q = 1) (hnd : IsNondegenerateLucasPair params.p params.q)
    (hρeven : Even (lucasURestrictedPeriod params 9)) :
    lucasUPeriod params 9 = 2 * lucasURestrictedPeriod params 9 :=
  (lucasUPeriod_of_q_eq_one params hq hnd 9 (by decide)).2 3 2
    (by decide) (by decide) (by decide) (by decide) hρeven

/-- Over odd prime powers with even restricted period, the two periods differ. -/
theorem period_ne_restricted_of_prime_pow_even (params : LucasSequenceParams)
    (hq : params.q = 1) (hnd : IsNondegenerateLucasPair params.p params.q) (m : ℕ) (hm : 2 ≤ m)
    (ℓ i : ℕ) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hi : 1 ≤ i) (hmℓ : m = ℓ ^ i)
    (hρeven : Even (lucasURestrictedPeriod params m)) :
    lucasUPeriod params m ≠ lucasURestrictedPeriod params m := by
  have h2ρ := (lucasUPeriod_of_q_eq_one params hq hnd m hm).2 ℓ i hℓ hℓ2 hi hmℓ hρeven
  have hcop : IsCoprime (m : ℤ) params.q := by rw [hq]; exact isCoprime_one_right
  have hρpos : 0 < lucasURestrictedPeriod params m :=
    (lucasUPeriod_isPeriod_of_secondOrder params m (by omega) hcop _
      (lucasU_add_two params)).2.1
  omega

end MathlibExtTest.NumberTheory.Recurrences.LucasPeriodAverageLucasUPeriodOfQEqOne
