/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageIsLeastLucasAverageSetOfSixDvd
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Tactic.Linarith

/-! # Tests for multiples of six in the Lucas average set -/

namespace MathlibExtTest.NumberTheory.Recurrences.LucasPeriodAverageIsLeastLucasAverageSetOfSixDvd

open MetaMathlibExt

private def params : LucasSequenceParams := ⟨31, 31, by decide⟩

private theorem nondegenerate : IsNondegenerateLucasPair params.p params.q := by
  refine ⟨params.q_ne_zero, fun α β hsum hprod hfin => ?_⟩
  have hβ0 : β ≠ 0 := by
    rintro rfl
    norm_num [params] at hprod
  have hnorm := hfin.norm_eq_one
  rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hβ0)] at hnorm
  have hprod_norm := congrArg norm hprod
  rw [norm_mul, hnorm] at hprod_norm
  have htri := norm_add_le α β
  rw [hsum, hnorm] at htri
  norm_num [params] at hprod_norm htri
  nlinarith [norm_nonneg β]

private theorem congruences (n : ℕ) (hn : n ∣ 180) (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓn : ℓ ∣ n) :
    params.p ≡ 1 [ZMOD ℓ] ∧ -params.q ≡ -1 [ZMOD ℓ] := by
  have hd : ℓ ∣ 2 ^ 2 * (3 ^ 2 * 5) := hℓn.trans hn
  rcases hℓ.dvd_mul.mp hd with h₂ | h₃₅
  · rw [(Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp (hℓ.dvd_of_dvd_pow h₂)]
    decide
  rcases hℓ.dvd_mul.mp h₃₅ with h₃ | h₅
  · rw [(Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_three).mp (hℓ.dvd_of_dvd_pow h₃)]
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hℓ (by decide : Nat.Prime 5)).mp h₅]
    decide

-- The modulus includes higher powers of both 2 and 3 and the extra prime 5.
private theorem result :
    IsLeast {x | 180 ∣ x ∧ x ∈ lucasAverageSet params} 180 ∧
    IsLeast {x | 180 ∣ x ∧ x ∈ lucasPeriodSet params} 180 ∧ lucasAllAveragesIntegral params 180 :=
  isLeast_lucasAverageSet_of_six_dvd params nondegenerate 180 (by decide) (by decide)
    (congruences 180 dvd_rfl)

example : 180 ∈ lucasAverageSet params ∧ ∀ x ∈ lucasAverageSet params, 180 ∣ x → 180 ≤ x :=
  ⟨result.1.1.2, fun _ hx hd => result.1.2 ⟨hd, hx⟩⟩

example : 180 ∈ lucasPeriodSet params ∧ ∀ x ∈ lucasPeriodSet params, 180 ∣ x → 180 ≤ x :=
  ⟨result.2.1.1.2, fun _ hx hd => result.2.1.2 ⟨hd, hx⟩⟩

-- The companion sequence has a different initial pair from the fundamental Lucas sequence.
example : (180 : ℤ) ∣ ∑ i ∈ Finset.Icc 1 180, lucasV params i :=
  result.2.2 (lucasV params) (lucasV_add_two params)

example : 6 ∈ lucasAverageSet params :=
  (isLeast_lucasAverageSet_of_six_dvd params nondegenerate 6 (by decide) dvd_rfl
    (congruences 6 (by decide))).1.1.2

end MathlibExtTest.NumberTheory.Recurrences.LucasPeriodAverageIsLeastLucasAverageSetOfSixDvd
