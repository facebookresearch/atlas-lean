/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.CrootUnitFractions.DivisorFibers
public import MathlibExt.NumberTheory.PrimeCounting.PrimeReciprocalBounds

/-!
# A large common divisor from seven prime factors in a band

At the integer scale `N = B^140`, the interval `(B^105, B^133]` runs from `N^(3/4)`
to `N^(3/4 + 1/5)`. A band of primes in `(B^20, B^21]` has bounded reciprocal sum.
-/

namespace MathlibExt.NumberTheory.CrootUnitFractions

/-- For an integer `B > 1`, the primes in `(B^20,B^21]` have reciprocal sum at most `9`. -/
public theorem prime_band_sum_inv_le_nine {B : ℕ} (hB : 1 < B) :
    (∑ p ∈ Nat.primesLE (B ^ 21) \ Nat.primesLE (B ^ 20), (p : ℝ)⁻¹) ≤ 9 := by
  have hB' : (1 : ℝ) < B := by exact_mod_cast hB
  have hl := Real.log_pos hB'
  have hbound := Nat.sum_primesLE_sdiff_inv_le_log_div
    (y := (B : ℝ) ^ 20) (z := (B : ℝ) ^ 21)
    (one_lt_pow₀ hB' (by decide)) (one_lt_pow₀ hB' (by decide)).le
  simp only [← Nat.cast_pow, Nat.floor_natCast] at hbound
  refine hbound.trans ?_
  rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow, div_le_iff₀ (by positivity)]
  norm_num only [Nat.cast_ofNat]
  linarith

private theorem five_or_six_factors {B q : ℕ} (hB : 1 < B) (hq : 0 < q) (hmax : q ≤ B ^ 28) :
    ∃ r ≤ 6, B ^ 105 < q * (B ^ 20) ^ r ∧ q * (B ^ 21) ^ r ≤ B ^ 133 := by
  have hB₀ : 0 < B := Nat.zero_lt_one.trans hB
  by_cases hcut : q ≤ B ^ 6
  · refine ⟨6, le_rfl, ?_, ?_⟩
    · rw [← pow_mul B 20 6]
      exact (Nat.pow_lt_pow_right hB (by decide : 105 < 20 * 6)).trans_le
        (Nat.le_mul_of_pos_left (B ^ (20 * 6)) hq)
    · rw [← pow_mul B 21 6]
      exact (Nat.mul_le_mul_right _ hcut).trans <| (pow_add B 6 (21 * 6)).symm.le.trans
        (Nat.pow_le_pow_right hB₀ (by decide : 6 + 21 * 6 ≤ 133))
  · refine ⟨5, by decide, ?_, ?_⟩
    · rw [← pow_mul B 20 5]
      exact (Nat.pow_lt_pow_right hB (by decide : 105 < 6 + 20 * 5)).trans_le <|
        (pow_add B 6 (20 * 5)).le.trans (Nat.mul_le_mul_right _ (Nat.le_of_not_ge hcut))
    · rw [← pow_mul B 21 5]
      exact (Nat.mul_le_mul_right _ hmax).trans <| (pow_add B 28 (21 * 5)).symm.le.trans
        (Nat.pow_le_pow_right hB₀ (by decide : 28 + 21 * 5 ≤ 133))

/-- Let `B > 1` and let `q ≤ B^28` be prime. Suppose every member of `H` is a nonzero multiple
of `q` with at least seven distinct prime factors in `P ⊆ (B^20,B^21]`, all primes. If `A ≥ 0`
and the reciprocal sum of `H` exceeds `A * exp 9`, there is a squarefree `d` on at most six
primes of `P` with `B^105 < q*d ≤ B^133` whose multiple fiber has mass above `A / d`. -/
public theorem exists_large_divisor_fiber_of_seven_primes {B q : ℕ} {P H : Finset ℕ} {A : ℝ}
    (hB : 1 < B) (hq : q.Prime) (hqB : q ≤ B ^ 28) (hA : 0 ≤ A)
    (hP : P ⊆ Nat.primesLE (B ^ 21) \ Nat.primesLE (B ^ 20))
    (hH : ∀ n ∈ H, n ≠ 0 ∧ q ∣ n ∧ 7 ≤ (P ∩ n.primeFactors).card)
    (hmass : A * Real.exp 9 < ∑ n ∈ H, (n : ℝ)⁻¹) :
    ∃ d : ℕ, Squarefree d ∧ d.primeFactors ⊆ P ∧ d.primeFactors.card ≤ 6 ∧
      B ^ 105 < q * d ∧ q * d ≤ B ^ 133 ∧ A / d < ∑ n ∈ H with q * d ∣ n, (n : ℝ)⁻¹ := by
  obtain ⟨r, hr, hl, hu⟩ := five_or_six_factors hB hq.pos hqB
  have hband (p : ℕ) (hp : p ∈ P) : p.Prime ∧ B ^ 20 ≤ p ∧ p ≤ B ^ 21 := by
    obtain ⟨hin, hout⟩ := Finset.mem_sdiff.mp (hP hp)
    obtain ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hin
    exact ⟨hpr, le_of_not_ge (fun h ↦ hout (Nat.mem_primesLE.mpr ⟨h, hpr⟩)), hle⟩
  have hcard (n : ℕ) (hn : n ∈ H) : r ≤ ((P ∩ n.primeFactors).erase q).card := by
    have hseven := (hH n hn).2.2
    by_cases hmem : q ∈ P ∩ n.primeFactors
    · rw [Finset.card_erase_of_mem hmem]
      omega
    · rw [Finset.erase_eq_of_notMem hmem]
      omega
  have hsum : (∑ p ∈ P, (p : ℝ)⁻¹) ≤ 9 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hP fun p _ _ ↦ by positivity).trans
      (prime_band_sum_inv_le_nine hB)
  obtain ⟨d, hsq, hs, hc, hmin, hmax, hf⟩ := exists_large_fiber_on_prime_band hA hq hband
    (fun n hn ↦ ⟨(hH n hn).1, (hH n hn).2.1, hcard n hn⟩)
    ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum) hA).trans_lt hmass)
  exact ⟨d, hsq, hs, hc.le.trans hr, hl.trans_le (Nat.mul_le_mul_left q hmin),
    (Nat.mul_le_mul_left q hmax).trans hu, hf⟩

end MathlibExt.NumberTheory.CrootUnitFractions
