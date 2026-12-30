/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.EgyptianLeastStart.Fillers
public import MathlibExt.NumberTheory.EgyptianLeastStart.ResidueSets
import Mathlib.Data.Nat.Cast.Field

/-!
# Correcting the numerator at a prime-power index

At a strict change through the height, the index is a power of an odd prime `p`.
Remove that power from the modulus before reducing modulo `p`. The complementary
divisors of the scaled denominators then reduce to a common nonzero factor times
the original inverses.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.NumberTheory.EgyptianLeastStart

open Finset

variable {t u U N p k B d : ℕ}

private lemma scaled_dvd (hp : p.Prime) (hk : u + 1 = p ^ k) (hp' : p ≤ u + 1)
    {j : ℕ} (hd : ∃ i a : ℕ, 0 < a ∧ a < p ∧ d = 2 ^ i * a)
    (hN : 2 ^ j * (u + 1) * d ≤ N) : 2 ^ j * (u + 1) * d ∣ modulus N (u + 1) := by
  obtain ⟨i, a, ha, hap, rfl⟩ := hd
  have hc : (u + 1).Coprime a := by
    rw [hk]
    exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ha hap)).pow_left _
  have hdiv := hc.mul_dvd_of_dvd_of_dvd (dvd_lcmUpto (Nat.succ_pos u) le_rfl)
    (dvd_lcmUpto ha (hap.le.trans hp'))
  rw [show 2 ^ j * (u + 1) * (2 ^ i * a) = 2 ^ (j + i) * ((u + 1) * a) by
    rw [pow_add]; ring] at hN ⊢
  exact dyadic_mul_dvd_modulus (by positivity) hdiv hN

private lemma new_index (hq : modulus N (u + 1) / modulus N u = p)
    (hnd : ¬p ∣ modulus N (u + 1) / (u + 1)) : ¬u + 1 ∣ modulus N u := by
  have hd : modulus N u ∣ modulus N (u + 1) := modulus_dvd (Nat.le_succ _)
  intro hu
  apply hnd
  rw [Nat.dvd_div_iff_mul_dvd (hu.trans hd), ← hq]
  exact (mul_dvd_mul_right hu _).trans (dvd_of_eq (Nat.mul_div_cancel' hd))

/-- Use `Nat.div_div_eq_div_mul` and `Nat.cast_div` to remove `q` before inverting
the factors `B` and `d` which are nonzero modulo the prime. -/
private lemma scaled_cast [Fact p.Prime] {A q : ℕ} (h : B * q * d ∣ A)
    (hB : (B : ZMod p) ≠ 0) (hd : (d : ZMod p) ≠ 0) :
    (↑(A / (B * q * d)) : ZMod p) = (↑(A / q) : ZMod p) / B * (d : ZMod p)⁻¹ := by
  rw [show B * q * d = q * (B * d) by ring] at h ⊢
  have hq := (dvd_mul_right q _).trans h
  have hne : (↑(B * d) : ZMod p) ≠ 0 := by rw [Nat.cast_mul]; exact mul_ne_zero hB hd
  rw [← Nat.div_div_eq_div_mul, Nat.cast_div ((Nat.dvd_div_iff_mul_dvd hq).mpr h) hne,
    Nat.cast_mul, div_mul_eq_div_div, div_eq_mul_inv _ (d : ZMod p)]

/-- Given a positive denominator bound `U` covering the odd primes through `100t`, at
each index from 2 through `100t` we can correct any integer numerator modulo the quotient
of successive moduli, with scaled cost at most `10⁻⁶`. Every denominator selected is a
divisor of the current modulus belonging to the pool at this index. -/
theorem correction (hU : Adequate (100 * t) U) (hu : 1 ≤ u) (ht : u < 100 * t) (z : ℤ) :
    let M := modulus (height t U)
    ∃ s : Finset ℕ, (∀ n ∈ s, Pool t (height t U) (u + 1) n ∧ n ∣ M (u + 1)) ∧
      ((↑(M (u + 1) / M u) : ℤ) ∣ z - ∑ n ∈ s, (↑(M (u + 1) / n) : ℤ)) ∧
      (t : ℚ) * (∑ n ∈ s, (1 : ℚ) / n) ≤ 1 / 1000000 := by
  intro M
  by_cases he : M (u + 1) = M u
  · refine ⟨∅, by simp, ?_, by simp⟩
    rw [he, Nat.div_self (modulus_pos _ _), Nat.cast_one]
    exact one_dvd _
  obtain ⟨p, hp, ho, ⟨k, hk⟩, hq, hnd⟩ :=
    modulus_change (ht.trans_le (le_height t hU.1)) he
  have hp' : p ≤ u + 1 := by
    have hk' : k ≠ 0 := by rintro rfl; rw [pow_zero] at hk; omega
    rw [hk]
    exact Nat.le_self_pow hk' _
  obtain ⟨j, hl, hh⟩ := dyadic_multiple (u := u + 1) (Nat.succ_pos _)
    (show u + 1 ≤ cutoff t U from Nat.le_trans ht (le_cutoff _ _))
  let m := 2 ^ j * (u + 1)
  have hm : 0 < m := by unfold m; positivity
  let : Fact p.Prime := ⟨hp⟩
  let c : ZMod p := ↑(M (u + 1) / (u + 1)) / ↑(2 ^ j : ℕ)
  have hB : (↑(2 ^ j : ℕ) : ZMod p) ≠ 0 :=
    denominator_ne_zero hp ho ⟨j, 1, Nat.one_pos, hp.one_lt, (mul_one _).symm⟩
  have hc : c ≠ 0 := div_ne_zero (mt (ZMod.natCast_eq_zero_iff _ _).mp hnd) hB
  obtain ⟨s, hs, hz⟩ := hU.2 p hp ho (hp'.trans ht) ((z : ZMod p) / c)
  have hsd (d : ℕ) (hd : d ∈ s) : 0 < d ∧ d ≤ U := by
    refine ⟨?_, (hs d hd).1⟩
    obtain ⟨i, a, ha, _, rfl⟩ := (hs d hd).2
    positivity
  have hN (d : ℕ) (hd : d ∈ s) : m * d ≤ height t U :=
    Nat.mul_le_mul hh (hs d hd).1
  have hdiv (d : ℕ) (hd : d ∈ s) : m * d ∣ M (u + 1) :=
    scaled_dvd hp hk hp' (hs d hd).2 (hN d hd)
  refine ⟨s.image (m * ·), ?_, ?_, correction_cost hl hsd⟩
  · intro n hn
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hn
    refine ⟨Or.inr ⟨?_, hN d hd, hdiv d hd, ?_⟩, hdiv d hd⟩
    · exact ((le_cutoff _ _).trans_lt hl).trans_le
        (Nat.le_mul_of_pos_right _ (hsd d hd).1)
    · rw [Nat.add_sub_cancel]
      exact fun h => new_index hq hnd (((dvd_mul_left _ _).trans (dvd_mul_right m d)).trans h)
  · rw [show M (u + 1) / M u = p from hq, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
      Int.cast_sub, Int.cast_sum, sub_eq_zero, sum_image (mul_right_injective₀ hm.ne').injOn]
    calc
      _ = c * ∑ d ∈ s, (d : ZMod p)⁻¹ := by rw [hz, mul_div_cancel₀ _ hc]
      _ = _ := by
        rw [mul_sum]
        refine sum_congr rfl fun d hd => ?_
        rw [Int.cast_natCast]
        exact (scaled_cast (hdiv d hd) hB (denominator_ne_zero hp ho (hs d hd).2)).symm

end MathlibExt.NumberTheory.EgyptianLeastStart
