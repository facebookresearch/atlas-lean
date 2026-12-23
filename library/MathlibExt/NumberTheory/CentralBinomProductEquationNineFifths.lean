/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum.Prime
import MathlibExt.NumberTheory.CentralBinomProductEquationCentralBinomAddNeOfBalanced
import MathlibExt.NumberTheory.ConsecutiveTwoThreePowers
import MathlibExt.NumberTheory.PrimeInterval.Breusch
import MathlibExt.NumberTheory.RemainderSetBoundsPrimeCounting
import MathlibExt.NumberTheory.RisingFactorialLCM

/-!
# A prime factor above `9m/5` in a product of consecutive integers

For `2 < m < n` with `n + m ≥ 150`, the product `n (n + 1) ⋯ (n + m - 1)` has a prime divisor
`p > 9m/5`.

## References

* Meaghan Allen, *Solvability of $\binom{2k}{k} = \binom{2a}{a}\binom{x+2b}{b}$*,
  INTEGERS 26 (2026), Article A26 (arXiv 2406.10404), Lemma 9, quoting Shanta and Shorey.
-/

namespace MetaMathlibExt

open Finset

/-- Let `n, m ≥ 1`. If every prime divisor of `n (n + 1) ⋯ (n + m - 1)` is at most `M`, then
`n ^ (m - π(M)) ≤ (m - 1)!`, where the exponent is `0` if `π(M) ≥ m`. -/
private lemma pow_sub_primeCounting_le_factorial {n m M : ℕ} (hn : 0 < n) (hm : 0 < m)
    (h : ∀ p, p.Prime → p ∣ ∏ i ∈ range m, (n + i) → p ≤ M) :
    n ^ (m - M.primeCounting) ≤ (m - 1).factorial := by
  -- For each prime `p`, the factor `n + f p` carries the largest power of `p`.
  have hex (p : ℕ) : ∃ j ∈ range m, ∀ i ∈ range m,
      (n + i).factorization p ≤ (n + j).factorization p :=
    exists_max_image _ _ (nonempty_range_iff.2 hm.ne')
  choose f hf hmax using hex
  let S := M.primesLE.image f
  have hS : S ⊆ range m := image_subset_iff.2 fun p _ ↦ hf p
  -- The least common multiple of all the factors divides the product of the chosen ones.
  have hlcm : Nat.RisingFactorialLCM.intervalLCM n (n + m - 1) ∣ ∏ i ∈ S, (n + i) := by
    refine Finset.lcm_dvd fun x hx ↦ (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2 fun p k hp hpk ↦ ?_
    obtain ⟨i, hi, rfl⟩ : ∃ i < m, n + i = x := by
      rw [mem_Icc] at hx
      exact ⟨x - n, by omega, by omega⟩
    rcases k.eq_zero_or_pos with rfl | hk
    · simp
    have hpM : p ≤ M := h p hp (((dvd_pow_self p hk.ne').trans hpk).trans
      (dvd_prod_of_mem _ (mem_range.2 hi)))
    refine dvd_trans ?_ (dvd_prod_of_mem _
      (mem_image_of_mem f (Nat.mem_primesLE.2 ⟨hpM, hp⟩)))
    rw [id, hp.pow_dvd_iff_le_factorization (by omega)] at hpk
    rw [hp.pow_dvd_iff_le_factorization (by omega)]
    exact hpk.trans (hmax p i (mem_range.2 hi))
  have hdvd : ∏ i ∈ range m \ S, (n + i) ∣ (m - 1).factorial := by
    have h' := Nat.RisingFactorialLCM.ascFactorial_dvd_factorial_mul_intervalLCM n m hn hm
    rw [Nat.ascFactorial_eq_prod_range, ← prod_sdiff hS] at h'
    exact Nat.dvd_of_mul_dvd_mul_right (prod_pos fun i _ ↦ by omega)
      (h'.trans (mul_dvd_mul_left _ hlcm))
  calc
    n ^ (m - M.primeCounting) ≤ n ^ #(range m \ S) := by
      refine Nat.pow_le_pow_right hn ?_
      rw [card_sdiff_of_subset hS, card_range, ← Nat.primesLE_card_eq_primeCounting]
      exact Nat.sub_le_sub_left card_image_le _
    _ ≤ ∏ i ∈ range m \ S, (n + i) := by
      rw [← prod_const]
      exact prod_le_prod fun i _ ↦ Nat.le_add_right n i
    _ ≤ _ := Nat.le_of_dvd (Nat.factorial_pos _) hdvd

/-- The numerical bound for `5 ≤ m < 100`: `(m - 1)! < b ^ (m - π(9m/5))`, where `b` is the larger
of `8m` and `150`, or `158` for `m = 11`. -/
private lemma factorial_lt_pow_of_lt_hundred : ∀ m < 100, 5 ≤ m →
    (m - 1).factorial < max (if m = 11 then 158 else 150) (8 * m) ^
      (m - (9 * m / 5).primeCounting) := by
  decide +kernel

/-- The numerical bound for `m ≥ 100`: `(m - 1)! < n ^ (m - π(9m/5))` for all `n ≥ 8m`. -/
private lemma factorial_lt_pow_of_hundred_le {n m : ℕ} (hm : 100 ≤ m) (hn : 8 * m ≤ n) :
    (m - 1).factorial < n ^ (m - (9 * m / 5).primeCounting) := by
  let X := 9 * m / 5
  let P := X.primeCounting
  have hm' : (100 : ℝ) ≤ m := by exact_mod_cast hm
  have hX : (180 : ℝ) ≤ X := by exact_mod_cast (by omega : 180 ≤ 9 * m / 5)
  have hXm : 5 * (X : ℝ) ≤ 9 * m := by exact_mod_cast (by omega : 5 * (9 * m / 5) ≤ 9 * m)
  have hmX : 8 * (m : ℝ) ≤ 3 ^ 2 / 2 * X := by
    have : 16 * (m : ℝ) ≤ 9 * X := by exact_mod_cast (by omega : 16 * m ≤ 9 * (9 * m / 5))
    linarith
  have hP0 : (0 : ℝ) ≤ P := P.cast_nonneg
  have hlogX : 5.19 < Real.log X := by
    refine lt_of_lt_of_le ?_ (Real.log_le_log (by norm_num) hX)
    rw [show (180 : ℝ) = 2 ^ 2 * 3 ^ 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    norm_num
    linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9]
  have hP : P * Real.log X ≤ 2.34 * m := by
    have h := primeCounting_le_thirteen_tenths (n := X) (by omega)
    rw [le_div_iff₀ (by linarith)] at h
    linarith
  have hP' : 5.19 * (P : ℝ) ≤ 2.34 * m := by nlinarith
  have hlog8 : Real.log (8 * m) = 3 * Real.log 2 + Real.log m := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_mul (by norm_num) (by linarith), Real.log_pow]
    norm_num
  have hlog8X : Real.log (8 * m) ≤ Real.log X + 1.5041 := by
    refine (Real.log_le_log (by linarith) hmX).trans ?_
    rw [Real.log_mul (by norm_num) (by linarith), Real.log_div (by norm_num) (by norm_num),
      Real.log_pow]
    push_cast
    linarith [Real.log_two_gt_d9, Real.log_three_lt_d9]
  have hfac : Real.log (m - 1).factorial ≤ m * Real.log m - m + 1 := by
    have h := MathlibExt.NumberTheory.BreuschWanted.Internal.log_fact_upper (by omega : 1 ≤ m)
    rw [← Nat.mul_factorial_pred (by omega), Nat.cast_mul, Real.log_mul (by linarith)
      (by positivity)] at h
    linarith
  have hlogn : Real.log (8 * m) ≤ Real.log n :=
    Real.log_le_log (by linarith) (by exact_mod_cast hn)
  have hPm : (P : ℝ) ≤ m := by linarith
  have key : Real.log (m - 1).factorial < Real.log ((n : ℝ) ^ (m - P)) := by
    rw [Real.log_pow, Nat.cast_sub (by exact_mod_cast hPm)]
    nlinarith [mul_le_mul_of_nonneg_left hlogn (sub_nonneg.2 hPm),
      mul_le_mul_of_nonneg_left hlog8X hP0, Real.log_two_gt_d9]
  exact_mod_cast (Real.log_lt_log_iff (by positivity)
    (pow_pos (by exact_mod_cast (by omega : 0 < n)) _)).1 key

/-- A number `x ≠ 1` with no prime divisor `p ≥ 5` is divisible by `2` or by `3`. -/
private lemma two_dvd_or_three_dvd {x : ℕ} (hx : x ≠ 1) (h : ∀ p, p.Prime → 5 ≤ p → ¬ p ∣ x) :
    2 ∣ x ∨ 3 ∣ x := by
  obtain ⟨p, hp, hpx⟩ := Nat.exists_prime_and_dvd hx
  by_contra! hc
  exact h p hp (hp.five_le_of_ne_two_of_ne_three (by rintro rfl; exact hc.1 hpx)
    (by rintro rfl; exact hc.2 hpx)) hpx

/-- If `u ≥ 9` is odd and `v ≥ 9` differs from it by one, then `u` and `v` are not both free of
prime divisors `p ≥ 5`. -/
private lemma false_of_consecutive {u v : ℕ} (hu : 9 ≤ u) (hv : 9 ≤ v) (hu2 : ¬ 2 ∣ u)
    (huv : v = u + 1 ∨ u = v + 1) (h : ∀ p, p.Prime → 5 ≤ p → ¬ p ∣ u ∧ ¬ p ∣ v) : False := by
  -- `u` would be a power of three and `v` a power of two.
  have hu3 : 3 ∣ u := (two_dvd_or_three_dvd (by omega) fun p hp h5 ↦ (h p hp h5).1).resolve_left hu2
  have hu' := Nat.eq_prime_pow_of_unique_prime_dvd (n := u) (p := 3) (by omega) fun {p} hp hpu ↦ by
    by_contra h3
    exact (h p hp (hp.five_le_of_ne_two_of_ne_three (by rintro rfl; exact hu2 hpu) h3)).1 hpu
  have hv' := Nat.eq_prime_pow_of_unique_prime_dvd (n := v) (p := 2) (by omega) fun {p} hp hpv ↦ by
    by_contra h2
    exact (h p hp (hp.five_le_of_ne_two_of_ne_three h2 (by rintro rfl; omega))).2 hpv
  generalize u.primeFactorsList.length = k at hu'
  generalize v.primeFactorsList.length = l at hv'
  have hkl := (Nat.consecutive_two_three_powers l k).1 (by omega)
  simp only [mem_insert, mem_singleton, Prod.mk.injEq] at hkl
  rcases hkl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

/-- If `25 ≤ x < y ≤ x + 3`, then `x` or `y` has a prime divisor `p ≥ 5`. -/
private lemma exists_prime_five_le_dvd {x y : ℕ} (hx : 25 ≤ x) (hxy : x < y) (hyx : y ≤ x + 3) :
    ∃ p, p.Prime ∧ 5 ≤ p ∧ (p ∣ x ∨ p ∣ y) := by
  by_contra! h
  have hx' := two_dvd_or_three_dvd (by omega : x ≠ 1) fun p hp h5 ↦ (h p hp h5).1
  have hy' := two_dvd_or_three_dvd (by omega : y ≠ 1) fun p hp h5 ↦ (h p hp h5).2
  -- Divided by their common factor `q = y - x`, the two numbers are consecutive.
  obtain ⟨q, z, hz, rfl, rfl⟩ : ∃ q z, 9 ≤ z ∧ x = q * z ∧ y = q * (z + 1) := by
    obtain rfl | rfl | rfl : y = x + 1 ∨ y = x + 2 ∨ y = x + 3 := by omega
    · exact ⟨1, x, by omega, by omega, by omega⟩
    · exact ⟨2, x / 2, by omega, by omega, by omega⟩
    · exact ⟨3, x / 3, by omega, by omega, by omega⟩
  have hz' (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) : ¬ p ∣ z ∧ ¬ p ∣ z + 1 :=
    ⟨fun hpz ↦ (h p hp h5).1 (hpz.mul_left q), fun hpz ↦ (h p hp h5).2 (hpz.mul_left q)⟩
  by_cases h2 : 2 ∣ z
  · exact false_of_consecutive (by omega) hz (by omega) (.inr rfl) fun p hp h5 ↦ (hz' p hp h5).symm
  · exact false_of_consecutive hz (by omega) h2 (.inl rfl) hz'

/-- **A prime factor above $9m/5$ in a product of consecutive integers.** Let $m$ and $n$ be
natural numbers with $2 < m < n$ and $n + m \ge 150$. Then the product $n(n+1)\cdots(n+m-1)$ has
a prime divisor $p$ with $p > 9m/5$.

Source: Meaghan Allen, *Solvability of $\binom{2k}{k} = \binom{2a}{a}\binom{x+2b}{b}$*,
INTEGERS 26 (2026), Article A26, Lemma 9 (`integers-2026-A26-lem-9`), quoting Shanta and
Shorey. -/
public theorem exists_prime_dvd_prod_consecutive_gt_nine_fifths (n m : ℕ) (hm : 2 < m)
    (hmn : m < n) (h150 : 150 ≤ n + m) :
    ∃ p, p.Prime ∧ p ∣ ∏ i ∈ range m, (n + i) ∧ 9 * m < 5 * p := by
  by_contra! h
  have hdvd {p i : ℕ} (hp : p.Prime) (hi : i < m) (hpi : p ∣ n + i) : 5 * p ≤ 9 * m :=
    h p hp (hpi.trans (dvd_prod_of_mem (n + ·) (mem_range.2 hi)))
  -- No factor is a prime above `9m/5`, so the factors start beyond `8m + 1`.
  have hprime {p : ℕ} (hp : p.Prime) (hnp : n ≤ p) (hpn : p < n + m) : 5 * p ≤ 9 * m :=
    hdvd (i := p - n) hp (by omega) (by rw [Nat.add_sub_cancel' hnp])
  have h₁ : 150 ≤ n ∨ 83 ≤ m := by
    by_contra! hc
    have := hprime (p := 149) (by norm_num) (by omega) (by omega)
    omega
  have h₂ : 9 * m < 5 * (n - 1) := by
    by_contra! hc
    obtain ⟨p, hp, hlow, hupp⟩ := exists_prime_of_seventy_five_le m (by omega)
    have := hprime hp (by omega) (by omega)
    omega
  have h₃ : 8 * m + 1 < n := by
    by_contra! hc
    obtain ⟨p, hp, hlow, hupp⟩ := MathlibExt.NumberTheory.BreuschWanted.breusch_prime_interval
      (n - 1 : ℕ) (by exact_mod_cast (by omega : 48 ≤ n - 1))
    have hlow' : n - 1 < p := by exact_mod_cast hlow
    have hupp' : 8 * p < 9 * (n - 1) := by
      have : 8 * (p : ℝ) < 9 * (n - 1 : ℕ) := by linarith
      exact_mod_cast this
    have := hprime hp (by omega) (by omega)
    omega
  rcases lt_or_ge m 5 with hm5 | hm5
  · -- For `m ≤ 4`, two of the factors have no prime divisor `p` with `5 ≤ p ≤ 9m/5`.
    have hres : ∀ m ∈ ({3, 4} : Finset ℕ), ∀ r < 35, ∃ j < m, ∃ i < j,
        ∀ p ∈ ({5, 7} : Finset ℕ), 5 * p ≤ 9 * m → ¬ p ∣ r + i ∧ ¬ p ∣ r + j := by
      decide
    obtain ⟨j, hj, i, hij, hres⟩ := hres m (by rw [mem_insert, mem_singleton]; omega) (n % 35)
      (Nat.mod_lt _ (by decide))
    obtain ⟨p, hp, h5, hpij⟩ := exists_prime_five_le_dvd (by omega : 25 ≤ n + i)
      (by omega : n + i < n + j) (by omega)
    have hpm := hpij.elim (hdvd hp (by omega)) (hdvd hp hj)
    obtain rfl | rfl | rfl : p = 5 ∨ p = 6 ∨ p = 7 := by omega
    · have := hres 5 (by decide) hpm
      omega
    · exact absurd hp (by decide)
    · have := hres 7 (by decide) hpm
      omega
  · have h₄ : m = 11 → 158 ≤ n := by
      rintro rfl
      by_contra! hc
      have := hprime (p := 157) (by norm_num) (by omega) (by omega)
      omega
    refine (pow_sub_primeCounting_le_factorial (m := m) (M := 9 * m / 5) (by omega : 0 < n)
      (by omega) fun p hp hpd ↦ ?_).not_gt ?_
    · have := h p hp hpd
      omega
    rcases lt_or_ge m 100 with hm100 | hm100
    · refine (factorial_lt_pow_of_lt_hundred m hm100 hm5).trans_le (Nat.pow_le_pow_left ?_ _)
      split_ifs <;> omega
    · exact factorial_lt_pow_of_hundred_le hm100 (by omega)

end MetaMathlibExt
