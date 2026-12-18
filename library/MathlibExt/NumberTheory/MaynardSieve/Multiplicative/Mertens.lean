/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.PrimeCounting

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic
import MathlibExt.NumberTheory.MaynardSieve.Multiplicative.Basic
import MathlibExt.NumberTheory.PrimeCounting.PrimeReciprocalBounds

/-!
# Mertens-type upper bounds and their consequences

* `sum_primesLE_inv_le_log_log`: `∑_{p ≤ y} 1 / p ≤ 49 log log y + 49` for `y ≥ 3`. The proof
  splits the primes into the ranges `(2 ^ 2 ^ k, 2 ^ 2 ^ (k + 1)]`, on each of which Chebyshev's
  bound gives `∑ 1 / p ≤ 16`.
* `sum_primeFactors_log_div_le`: `∑_{p ∣ n} log p / p ≤ 20 (1 + log (1 + log (n + 1)))`.
* `self_div_totient_le`: `n / φ n ≤ e ^ 200 (1 + log (1 + log (n + 1))) ^ 98`.

In the last two, the primes `p ∣ n` with `p ≤ y = ⌊log (n + 1)⌋ + 3` are bounded by the sums over
all primes up to `y`, and there are at most `log n / log 2` primes `p ∣ n` in total.

## References

* [F. Mertens, *Ein Beitrag zur analytischen Zahlentheorie*][mertens1874beitrag]
* [G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers* (Theorems 427 and
  328)][hardy2008introduction]
* [J. Maynard, *Small gaps between primes* (Section 6, (6.8))][maynard2015smallgaps]
-/

@[expose] public section

open Finset

namespace MathlibExt.NumberTheory.MaynardSieve

private theorem sum_primesLE_two_pow_two_pow_inv_le (k : ℕ) :
    ∑ p ∈ Nat.primesLE (2 ^ 2 ^ k), (1 : ℝ) / p ≤ 1 / 2 + 16 * k := by
  induction k with
  | zero =>
    have hsub : Nat.primesLE (2 ^ 2 ^ 0) ⊆ {2} := by
      intro p hp
      obtain ⟨hp2, hpp⟩ := Nat.mem_primesLE.mp hp
      have := hpp.two_le
      norm_num at hp2
      exact mem_singleton.mpr (by omega)
    refine (sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ by positivity).trans ?_
    norm_num
  | succ k ih =>
    have hmono : Nat.primesLE (2 ^ 2 ^ k) ⊆ Nat.primesLE (2 ^ 2 ^ (k + 1)) :=
      Nat.primesLE_mono (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num)
        (by omega)))
    rw [← sum_sdiff hmono]
    have hy : (1 : ℝ) < ((2 ^ 2 ^ k : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_lt_two_pow (pow_ne_zero _ (by norm_num))
    have hz : (1 : ℝ) ≤ ((2 ^ 2 ^ (k + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_two_pow
    have h := Nat.sum_primesLE_sdiff_inv_le_log_div hy hz
    rw [Nat.floor_natCast, Nat.floor_natCast] at h
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have e : 8 * Real.log ((2 ^ 2 ^ (k + 1) : ℕ) : ℝ) / Real.log ((2 ^ 2 ^ k : ℕ) : ℝ) = 16 := by
      push_cast
      rw [Real.log_pow, Real.log_pow, pow_succ]
      push_cast
      field_simp
      ring
    rw [e] at h
    simp only [one_div] at ih ⊢
    push_cast
    linarith

/-- **Mertens-type upper bound.** For every real `y ≥ 3`,
`∑_{p ≤ y} 1 / p ≤ 49 log log y + 49`, an explicit upper bound of the form of Mertens' estimate
(Hardy and Wright, Theorem 427, give `∑_{p ≤ y} 1 / p = log log y + B + o(1)`). -/
private theorem sum_primesLE_inv_le_log_log {y : ℝ} (hy : 3 ≤ y) :
    ∑ p ∈ Nat.primesLE ⌊y⌋₊, (1 : ℝ) / p ≤ 49 * Real.log (Real.log y) + 49 := by
  have hlog2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hlog2' : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  have hlog3 : 1 < Real.log y := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    linarith [Real.exp_one_lt_d9]
  set t := Real.log (Real.log y / Real.log 2) / Real.log 2
  have ht : 0 ≤ t := by
    refine div_nonneg (Real.log_nonneg ?_) (by linarith)
    rw [le_div_iff₀ (by linarith)]
    linarith
  set k := ⌈t⌉₊
  have hk : (k : ℝ) < t + 1 := Nat.ceil_lt_add_one ht
  have hkt : t ≤ k := Nat.le_ceil t
  -- `y ≤ 2 ^ 2 ^ k`
  have h2k : Real.log y / Real.log 2 ≤ (2 : ℝ) ^ k := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow]
    have := (div_le_iff₀ (by linarith : (0 : ℝ) < Real.log 2)).mp hkt
    linarith
  have hyk : y ≤ ((2 ^ 2 ^ k : ℕ) : ℝ) := by
    rw [← Real.log_le_log_iff (by linarith) (by positivity)]
    push_cast
    rw [Real.log_pow]
    push_cast
    have := (div_le_iff₀ (by linarith : (0 : ℝ) < Real.log 2)).mp h2k
    linarith
  have hfl : ⌊y⌋₊ ≤ 2 ^ 2 ^ k := Nat.floor_le_of_le hyk
  have hsum := (sum_le_sum_of_subset_of_nonneg (Nat.primesLE_mono hfl)
    fun p _ _ ↦ by positivity).trans (sum_primesLE_two_pow_two_pow_inv_le k)
  -- `t ≤ 2 (log log y + 1)`
  have hll : 0 ≤ Real.log (Real.log y) := Real.log_nonneg hlog3.le
  have hll2 : -1 ≤ Real.log (Real.log 2) := by
    have : Real.log (1 / 2) ≤ Real.log (Real.log 2) :=
      Real.log_le_log (by norm_num) (by linarith)
    rw [one_div, Real.log_inv] at this
    linarith
  have htle : t ≤ 2 * (Real.log (Real.log y) + 1) := by
    rw [div_le_iff₀ (by linarith), Real.log_div (by linarith) (by linarith)]
    nlinarith
  linarith

private theorem card_primeFactors_mul_log_two_le {n : ℕ} (hn : 1 ≤ n) :
    (n.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log n := by
  have h : 2 ^ n.primeFactors.card ≤ n :=
    (pow_card_le_prod _ _ _ fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le).trans
      (Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n))
  have h' : ((2 ^ n.primeFactors.card : ℕ) : ℝ) ≤ n := by exact_mod_cast h
  have := Real.log_le_log (by positivity) h'
  push_cast at this
  rwa [Real.log_pow] at this

/-- Shared setup: with `L = log (n + 1)` and `y = ⌊L⌋ + 3`, the number of prime factors of `n`
is at most `2 L`, `L < y`, and `log y ≤ 2 (1 + log (1 + L))`. -/
private theorem prime_factor_setup {n : ℕ} (hn : 1 ≤ n) :
    (n.primeFactors.card : ℝ) ≤ 2 * Real.log ((n : ℝ) + 1) ∧
    Real.log ((n : ℝ) + 1) < ((⌊Real.log ((n : ℝ) + 1)⌋₊ + 3 : ℕ) : ℝ) ∧
    Real.log ((⌊Real.log ((n : ℝ) + 1)⌋₊ + 3 : ℕ) : ℝ) ≤
      2 * (1 + Real.log (1 + Real.log ((n : ℝ) + 1))) := by
  set L := Real.log ((n : ℝ) + 1)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have hlog2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  refine ⟨?_, ?_, ?_⟩
  · have h1 := card_primeFactors_mul_log_two_le hn
    have h2 : Real.log n ≤ L := Real.log_le_log (by linarith) (by linarith)
    have h3 : (0 : ℝ) ≤ n.primeFactors.card := Nat.cast_nonneg _
    nlinarith
  · push_cast
    linarith [Nat.lt_floor_add_one L]
  · have hy : ((⌊L⌋₊ + 3 : ℕ) : ℝ) ≤ 3 * (1 + L) := by
      push_cast
      linarith [Nat.floor_le hL0]
    have h1 : Real.log ((⌊L⌋₊ + 3 : ℕ) : ℝ) ≤ Real.log 3 + Real.log (1 + L) := by
      rw [← Real.log_mul (by norm_num) (by linarith)]
      exact Real.log_le_log (by positivity) hy
    have h3 : Real.log 3 ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have : (2.7182818283 : ℝ) ^ 2 ≤ Real.exp 1 ^ 2 :=
        pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 2
      rw [← Real.exp_nat_mul] at this
      norm_num at this ⊢
      linarith
    have h4 : 0 ≤ Real.log (1 + L) := Real.log_nonneg (by linarith)
    linarith

/-- **Sum of `log p / p` over the prime factors of `n`.** For every `n ≥ 1`,
`∑_{p ∣ n} log p / p ≤ 20 (1 + log (1 + log (n + 1)))`.

Source: derived here, from the Chebyshev-type bound `Nat.sum_primesLE_log_div_le`. Bounds of this
kind (`∑_{p ∣ W} log p / p ≪ log D₀`) are used in
[J. Maynard, *Small gaps between primes* (Section 6, (6.8))][maynard2015smallgaps]. -/
theorem sum_primeFactors_log_div_le {n : ℕ} (hn : 1 ≤ n) :
    ∑ p ∈ n.primeFactors, Real.log p / p ≤
      20 * (1 + Real.log (1 + Real.log ((n : ℝ) + 1))) := by
  obtain ⟨hcard, hLy, hlogy⟩ := prime_factor_setup hn
  set L := Real.log ((n : ℝ) + 1)
  set y := ⌊L⌋₊ + 3
  have hy3 : (3 : ℝ) ≤ y := by simp [y]
  have hye : Real.exp 1 ≤ y := by linarith [Real.exp_one_lt_d9]
  have hlogy0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  rw [← sum_filter_add_sum_filter_not n.primeFactors (· ≤ y)]
  have hsmall : ∑ p ∈ n.primeFactors.filter (· ≤ y), Real.log p / p ≤ 8 * Real.log y := by
    refine (sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) fun p _ _ ↦
      div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)).trans
      (Nat.sum_primesLE_log_div_le y)
    obtain ⟨hpn, hpy⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨hpy, Nat.prime_of_mem_primeFactors hpn⟩
  have hlarge : ∑ p ∈ n.primeFactors.filter (fun p ↦ ¬ p ≤ y), Real.log p / p ≤
      2 * Real.log y := by
    calc ∑ p ∈ n.primeFactors.filter (fun p ↦ ¬ p ≤ y), Real.log p / p
        ≤ ∑ p ∈ n.primeFactors.filter (fun p ↦ ¬ p ≤ y), Real.log y / y := by
          refine sum_le_sum fun p hp ↦ ?_
          have hpy : (y : ℝ) ≤ p := by exact_mod_cast (not_le.mp (mem_filter.mp hp).2).le
          exact Real.log_div_self_antitoneOn (Set.mem_Ici.mpr hye)
            (Set.mem_Ici.mpr (hye.trans hpy)) hpy
      _ ≤ (n.primeFactors.card : ℝ) * (Real.log y / y) := by
          rw [sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast card_filter_le _ _
      _ ≤ 2 * L * (Real.log y / y) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ 2 * Real.log y := by
          rw [mul_div_assoc', div_le_iff₀ (by linarith)]
          nlinarith
  linarith

/-- **Upper bound for `n / φ n`.** For every `n ≥ 1`,
`n / φ n ≤ e ^ 200 (1 + log (1 + log (n + 1))) ^ 98`.

Sources: [F. Mertens, *Ein Beitrag zur analytischen Zahlentheorie*][mertens1874beitrag];
[G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers* (Theorems 427 and
328)][hardy2008introduction]. The bound and its constants are derived here, from an
explicit-constant form of Mertens' bound `∑_{p ≤ y} 1 / p ≪ log log y` (Theorem 427); Theorem 328
gives the sharp order `n / φ n ≤ (e ^ γ + o(1)) log log n`. -/
theorem self_div_totient_le {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) / n.totient ≤
      Real.exp 200 * (1 + Real.log (1 + Real.log ((n : ℝ) + 1))) ^ 98 := by
  obtain ⟨hcard, hLy, hlogy⟩ := prime_factor_setup hn
  set L := Real.log ((n : ℝ) + 1)
  set y := ⌊L⌋₊ + 3
  have hn0 : n ≠ 0 := by omega
  have hy3 : (3 : ℝ) ≤ y := by simp [y]
  have hL0 : 0 ≤ L := Real.log_nonneg (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
  set X := 1 + Real.log (1 + L)
  have hX1 : 1 ≤ X := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + L by linarith)
    simp only [X]
    linarith
  -- `n / φ n = ∏ (1 + 1 / (p - 1)) ≤ exp (2 ∑ 1 / p)`
  have hprod : (n : ℝ) / n.totient = ∏ p ∈ n.primeFactors, (1 + 1 / ((p : ℝ) - 1)) := by
    have h : (n.totient : ℝ) / n = ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) := by
      have h' : (n.totient : ℝ) = n * ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) := by
        simpa [one_div] using congrArg (fun q : ℚ ↦ (q : ℝ)) (Nat.totient_eq_mul_prod_factors n)
      rw [h', mul_div_cancel_left₀ _ (by exact_mod_cast hn0)]
    rw [show (n : ℝ) / n.totient = ((n.totient : ℝ) / n)⁻¹ by rw [inv_div], h,
      ← prod_inv_distrib]
    refine prod_congr rfl fun p hp ↦ ?_
    have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have : (0 : ℝ) < p - 1 := by linarith
    field_simp
    ring
  have hexp : (n : ℝ) / n.totient ≤ Real.exp (2 * ∑ p ∈ n.primeFactors, (1 : ℝ) / p) := by
    rw [hprod, mul_sum]
    refine (prod_one_add_le_exp_sum_of_nonneg_on _ fun p hp ↦ ?_).trans (Real.exp_le_exp.mpr
      (sum_le_sum fun p hp ↦ ?_))
    · have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have : (0 : ℝ) < p - 1 := by linarith
      positivity
    · have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have : (0 : ℝ) < p - 1 := by linarith
      rw [div_le_iff₀ this, mul_one_div, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
      linarith
  -- `∑_{p ∣ n} 1 / p ≤ 49 log X + 100`
  have hsum : ∑ p ∈ n.primeFactors, (1 : ℝ) / p ≤ 49 * Real.log X + 100 := by
    rw [← sum_filter_add_sum_filter_not n.primeFactors (· ≤ y)]
    have hsmall : ∑ p ∈ n.primeFactors.filter (· ≤ y), (1 : ℝ) / p ≤
        49 * Real.log (Real.log y) + 49 := by
      have h := sum_primesLE_inv_le_log_log hy3
      rw [Nat.floor_natCast] at h
      refine (sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) fun p _ _ ↦ by positivity).trans h
      obtain ⟨hpn, hpy⟩ := mem_filter.mp hp
      exact Nat.mem_primesLE.mpr ⟨hpy, Nat.prime_of_mem_primeFactors hpn⟩
    have hlarge : ∑ p ∈ n.primeFactors.filter (fun p ↦ ¬ p ≤ y), (1 : ℝ) / p ≤ 2 := by
      calc ∑ p ∈ n.primeFactors.filter (fun p ↦ ¬ p ≤ y), (1 : ℝ) / p
          ≤ ∑ p ∈ n.primeFactors.filter (fun p ↦ ¬ p ≤ y), (1 : ℝ) / y := by
            refine sum_le_sum fun p hp ↦ ?_
            have hpy : (y : ℝ) ≤ p := by exact_mod_cast (not_le.mp (mem_filter.mp hp).2).le
            exact one_div_le_one_div_of_le (by linarith) hpy
        _ ≤ (n.primeFactors.card : ℝ) * (1 / y) := by
            rw [sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast card_filter_le _ _
        _ ≤ 2 * L * (1 / y) := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ ≤ 2 := by
            rw [mul_one_div, div_le_iff₀ (by linarith)]
            linarith
    have hll : Real.log (Real.log y) ≤ Real.log 2 + Real.log X := by
      rw [← Real.log_mul (by norm_num) (by linarith)]
      have : 0 < Real.log y := Real.log_pos (by linarith)
      exact Real.log_le_log this hlogy
    have hlog2 : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      linarith [Real.exp_one_gt_d9]
    linarith
  calc (n : ℝ) / n.totient ≤ Real.exp (2 * ∑ p ∈ n.primeFactors, (1 : ℝ) / p) := hexp
    _ ≤ Real.exp (200 + 98 * Real.log X) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp 200 * X ^ 98 := by
        rw [Real.exp_add, show (98 : ℝ) * Real.log X = ((98 : ℕ) : ℝ) * Real.log X by norm_num,
          ← Real.log_pow, Real.exp_log (by positivity)]

/-- **Upper bound for `n / φ n`**, existential form: there are `C` and `c : ℕ` such that
`n / φ n ≤ C (1 + log (1 + log (n + 1))) ^ c` for all `n ≥ 1`.

Source: derived here, from `self_div_totient_le`. -/
theorem exists_self_div_totient_le : ∃ (C : ℝ) (c : ℕ), ∀ n : ℕ, 1 ≤ n →
    (n : ℝ) / n.totient ≤ C * (1 + Real.log (1 + Real.log ((n : ℝ) + 1))) ^ c :=
  ⟨Real.exp 200, 98, fun _ hn ↦ self_div_totient_le hn⟩

end MathlibExt.NumberTheory.MaynardSieve
