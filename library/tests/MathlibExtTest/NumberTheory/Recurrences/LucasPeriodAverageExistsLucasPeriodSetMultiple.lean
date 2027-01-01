/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageExistsLucasPeriodSetMultiple
import Mathlib.Order.Nat
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for least multiples in the Lucas period set

The pair `(13, 5)` tests prime separation, including a prime-power input. The pairs
`(1, -1)`, `(-1, -1)` and `(3, 1)` test unit values of `Q` and integral averages of
least multiples. Nondegeneracy is proved for every parameter fixture.

## References

* Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
  Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Theorem 2.11.
-/

namespace MathlibExtTest.NumberTheory.Recurrences.LucasPeriodAverageExistsLucasPeriodSetMultiple

open MetaMathlibExt

private theorem nondegenerate_large (P Q : ℤ) (hQ : Q ≠ 0)
    (hlarge : 4 * ‖(Q : ℂ)‖ < ‖(P : ℂ)‖ ^ 2) : IsNondegenerateLucasPair P Q := by
  refine ⟨hQ, fun α β hsum hprod hfin => ?_⟩
  have hβ : β ≠ 0 := by
    intro h
    rw [h, mul_zero] at hprod
    exact hQ (by exact_mod_cast hprod.symm)
  have hnorm : ‖α‖ = ‖β‖ := by
    have h := (Complex.isAbsoluteValueNorm.abvHom.isOfFinOrder hfin).eq_one
      (norm_nonneg (α / β))
    rw [Complex.norm_div] at h
    exact (div_eq_one_iff_eq (norm_ne_zero_iff.mpr hβ)).mp h
  have hprod_norm := congrArg norm hprod
  rw [Complex.norm_mul, hnorm] at hprod_norm
  have htri : ‖(P : ℂ)‖ ≤ 2 * ‖β‖ := by
    rw [← hsum]
    calc
      ‖α + β‖ ≤ ‖α‖ + ‖β‖ := norm_add_le _ _
      _ = 2 * ‖β‖ := by rw [hnorm]; ring
  nlinarith [norm_nonneg β, norm_nonneg (P : ℂ)]

private theorem nondegenerate_negative (P Q : ℤ) (hP : P ≠ 0) (hQ : Q < 0) :
    IsNondegenerateLucasPair P Q := by
  refine ⟨ne_of_lt hQ, fun α β hsum hprod hfin => ?_⟩
  have hβ : β ≠ 0 := by
    intro h
    rw [h, mul_zero] at hprod
    exact (ne_of_lt hQ) (by exact_mod_cast hprod.symm)
  have hnorm : ‖α‖ = ‖β‖ := by
    have h := (Complex.isAbsoluteValueNorm.abvHom.isOfFinOrder hfin).eq_one
      (norm_nonneg (α / β))
    rw [Complex.norm_div] at h
    exact (div_eq_one_iff_eq (norm_ne_zero_iff.mpr hβ)).mp h
  have hsq : Complex.normSq α = Complex.normSq β := by
    simp only [Complex.normSq_eq_norm_sq, hnorm]
  have hre := congrArg Complex.re hsum
  have him := congrArg Complex.im hsum
  have hpr := congrArg Complex.re hprod
  simp only [Complex.add_re, Complex.intCast_re] at hre
  simp only [Complex.add_im, Complex.intCast_im] at him
  simp only [Complex.mul_re, Complex.intCast_re] at hpr
  simp only [Complex.normSq_apply] at hsq
  have him' : α.im = -β.im := by linarith
  rw [him'] at hsq
  have hfac : (α.re - β.re) * (α.re + β.re) = 0 := by nlinarith
  have heq : α.re = β.re := by
    rcases mul_eq_zero.mp hfac with h | h
    · exact sub_eq_zero.mp h
    · exact False.elim (hP (by exact_mod_cast (hre.symm.trans h)))
  have hQ' : (Q : ℝ) < 0 := by exact_mod_cast hQ
  rw [heq] at hpr
  nlinarith [sq_nonneg β.re, sq_nonneg α.im]

private def separatedParams : LucasSequenceParams := ⟨13, 5, by decide⟩

private theorem separated_nondegenerate :
    IsNondegenerateLucasPair separatedParams.p separatedParams.q := by
  apply nondegenerate_large 13 5 (by decide)
  norm_num

private theorem five_condition :
    separatedParams.q ≠ 1 ∧ separatedParams.q ≠ -1 ∧
      ∀ p : ℕ, p.Prime → (p : ℤ) ∣ separatedParams.q → 5 ≤ p := by
  refine ⟨by decide, by decide, ?_⟩
  intro p hp hd
  have hd' : p ∣ 5 := Int.natCast_dvd_natCast.mp hd
  have hp5 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp hd'
  omega

private theorem nine_separated :
    ∀ p q : ℕ, p.Prime → q.Prime → p ∣ 9 → (q : ℤ) ∣ separatedParams.q → p < q := by
  intro p q hp hq hpn hqd
  have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
    (hp.dvd_of_dvd_pow (by simpa using hpn : p ∣ 3 ^ 2))
  have hq5 : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5)).mp
    (Int.natCast_dvd_natCast.mp hqd)
  omega

example : IsLeast {x | 1 ∣ x ∧ x ∈ lucasPeriodSet separatedParams} 1 :=
  (exists_lucasPeriodSet_multiple separatedParams separated_nondegenerate).1

example : ∃ x, 9 ∣ x ∧ x ∈ lucasPeriodSet separatedParams :=
  ((exists_lucasPeriodSet_multiple separatedParams separated_nondegenerate).2.1
    five_condition).1 9 (by decide) nine_separated

private theorem least_seventy_two :
    IsLeast {x | 9 ∣ x ∧ x ∈ lucasPeriodSet separatedParams} 72 := by
  refine ⟨⟨by decide, by decide, ?_, ?_⟩, ?_⟩
  · change ∃ a b : ℤ, a * 72 + b * 5 = 1
    exact ⟨-2, 29, by norm_num⟩
  · change Function.minimalPeriod
      (fun x : ZMod 72 × ZMod 72 => (x.2, (13 : ZMod 72) * x.2 - (5 : ZMod 72) * x.1))
      (0, 1) ∣ 72
    apply Function.isPeriodicPt_iff_minimalPeriod_dvd.mp
    decide +kernel
  · intro x hx
    by_contra hle
    obtain ⟨k, rfl⟩ := hx.1
    have hk : k < 8 := by omega
    have hret := Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr hx.2.2.2
    interval_cases k
    · exact (by omega : ¬ 0 < 9 * 0) hx.2.1
    all_goals
      revert hret
      decide +kernel

example : lucasAllAveragesIntegral separatedParams 72 :=
  ((exists_lucasPeriodSet_multiple separatedParams separated_nondegenerate).2.1
    five_condition).2.1 9 72 (by decide) nine_separated least_seventy_two
      ⟨4, -41, by norm_num [separatedParams]⟩

example : ∃ c, IsLeast {x | 9 ∣ x ∧ x ∈ lucasPeriodSet separatedParams} c ∧
    lucasAllAveragesIntegral separatedParams c := by
  classical
  have hex := ((exists_lucasPeriodSet_multiple separatedParams separated_nondegenerate).2.1
    five_condition).1 9 (by decide) nine_separated
  have hc := Nat.isLeast_find hex
  refine ⟨Nat.find hex, hc, ?_⟩
  apply ((exists_lucasPeriodSet_multiple separatedParams separated_nondegenerate).2.1
    five_condition).2.2 (by decide) (by decide) (by decide) ?_ 9 _ (by decide) ?_ hc
  · intro p hp hd
    have hd' : p ∣ 7 := Int.natCast_dvd_natCast.mp hd
    have hp7 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).mp hd'
    omega
  · intro p q hp hq hpn hqd
    have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
      (hp.dvd_of_dvd_pow (by simpa using hpn : p ∣ 3 ^ 2))
    have hqd' : q ∣ 5 * 7 := Int.natCast_dvd_natCast.mp hqd
    rcases hq.dvd_mul.mp hqd' with hq5 | hq7
    · have hq5' := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5)).mp hq5
      omega
    · have hq7' := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 7)).mp hq7
      omega

private def commonFactorParams : LucasSequenceParams := ⟨5, 5, by decide⟩
private def zeroFactorParams : LucasSequenceParams := ⟨6, 5, by decide⟩

example : ∃ x, 9 ∣ x ∧ x ∈ lucasPeriodSet commonFactorParams := by
  have hnd : IsNondegenerateLucasPair commonFactorParams.p commonFactorParams.q :=
    nondegenerate_large 5 5 (by decide) (by norm_num)
  exact ((exists_lucasPeriodSet_multiple commonFactorParams hnd).2.1 five_condition).1
    9 (by decide) nine_separated

example : lucasAllAveragesIntegral zeroFactorParams 1 := by
  have hnd : IsNondegenerateLucasPair zeroFactorParams.p zeroFactorParams.q :=
    nondegenerate_large 6 5 (by decide) (by norm_num)
  have h := exists_lucasPeriodSet_multiple zeroFactorParams hnd
  exact (h.2.1 five_condition).2.1 1 1 (by decide)
    (fun p _ hp _ hp1 _ => False.elim (hp.not_dvd_one hp1)) h.1
    ⟨1, 0, by norm_num [zeroFactorParams]⟩

example : ¬ ∃ x, 5 ∣ x ∧ x ∈ lucasPeriodSet separatedParams := by
  rintro ⟨x, h5, hx⟩
  have hu := hx.2.1.isUnit_of_dvd' (Int.natCast_dvd_natCast.mpr h5) (dvd_refl (5 : ℤ))
  have hd : (5 : ℤ) ∣ 1 := isUnit_iff_dvd_one.mp hu
  exact (by decide : Nat.Prime 5).not_dvd_one (Int.natCast_dvd_natCast.mp hd)

private def negativeFibonacciParams : LucasSequenceParams := ⟨-1, -1, by decide⟩
private def threeOneParams : LucasSequenceParams := ⟨3, 1, by decide⟩

private theorem fibonacci_nondegenerate :
    IsNondegenerateLucasPair fibonacciLucasParams.p fibonacciLucasParams.q :=
  nondegenerate_negative 1 (-1) (by decide) (by decide)

private theorem negativeFibonacci_nondegenerate :
    IsNondegenerateLucasPair negativeFibonacciParams.p negativeFibonacciParams.q :=
  nondegenerate_negative (-1) (-1) (by decide) (by decide)

private theorem threeOne_nondegenerate :
    IsNondegenerateLucasPair threeOneParams.p threeOneParams.q := by
  apply nondegenerate_large 3 1 (by decide)
  norm_num [Complex.norm_def]

example : ∃ c, IsLeast {x | 5 ∣ x ∧ x ∈ lucasPeriodSet fibonacciLucasParams} c ∧
    lucasAllAveragesIntegral fibonacciLucasParams c := by
  classical
  have h := exists_lucasPeriodSet_multiple fibonacciLucasParams fibonacci_nondegenerate
  have hex := h.2.2.1 (Or.inr rfl) 5 (by decide)
  have hc := Nat.isLeast_find hex
  exact ⟨Nat.find hex, hc, h.2.2.2 (Or.inl ⟨rfl, rfl⟩) 5 _ (by decide) hc⟩

example : ∃ c, IsLeast {x | 5 ∣ x ∧ x ∈ lucasPeriodSet negativeFibonacciParams} c ∧
    lucasAllAveragesIntegral negativeFibonacciParams c := by
  classical
  have h := exists_lucasPeriodSet_multiple negativeFibonacciParams negativeFibonacci_nondegenerate
  have hex := h.2.2.1 (Or.inr rfl) 5 (by decide)
  have hc := Nat.isLeast_find hex
  exact ⟨Nat.find hex, hc, h.2.2.2 (Or.inr (Or.inl ⟨rfl, rfl⟩)) 5 _ (by decide) hc⟩

example : ∃ c, IsLeast {x | 8 ∣ x ∧ x ∈ lucasPeriodSet threeOneParams} c ∧
    lucasAllAveragesIntegral threeOneParams c := by
  classical
  have h := exists_lucasPeriodSet_multiple threeOneParams threeOne_nondegenerate
  have hex := h.2.2.1 (Or.inl rfl) 8 (by decide)
  have hc := Nat.isLeast_find hex
  exact ⟨Nat.find hex, hc, h.2.2.2 (Or.inr (Or.inr ⟨rfl, rfl⟩)) 8 _ (by decide) hc⟩

end MathlibExtTest.NumberTheory.Recurrences.LucasPeriodAverageExistsLucasPeriodSetMultiple
