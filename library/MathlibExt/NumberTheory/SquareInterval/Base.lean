/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SquareInterval.Defs

import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Initial estimate for the interval sieve

Removing the multiples of a prime amounts to counting survivors in a rescaled interval.
Starting from the exact count of odd integers gives a discrepancy bound at cutoff ten.
-/

namespace Nat.SquareInterval

open Finset

private lemma mem_rough_iff {a h : ℝ} (ha : 0 ≤ a) (hh : 0 < h) {k n : ℕ} :
    n ∈ rough a h k ↔
      (a < (n : ℝ) ∧ (n : ℝ) ≤ a + h) ∧ ∀ q ∈ primesLE k, ¬ q ∣ n := by
  have hab : 0 ≤ a + h := by positivity
  simp only [rough, mem_filter, mem_Ioc, Nat.floor_lt ha, Nat.le_floor_iff hab]

/-- For `a ≥ 0`, `h > 0` and a prime `p > k`, the number of multiples of `p` surviving
cutoff `k` in `(a, a + h]` equals the count at the same cutoff in `(a/p, (a + h)/p]`. -/
public theorem num_mul (a h : ℝ) (ha : 0 ≤ a) (hh : 0 < h) (k p : ℕ)
    (hp : p.Prime) (hlt : k < p) :
    ((#((rough a h k).filter (p ∣ ·)) : ℕ) : ℝ) = num (a / p) (h / p) k := by
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hmem (n : ℕ) :
      n ∈ rough (a / p) (h / p) k ↔ p * n ∈ (rough a h k).filter (p ∣ ·) := by
    rw [mem_rough_iff (div_nonneg ha hp'.le) (_root_.div_pos hh hp'), mem_filter,
      mem_rough_iff ha hh, ← add_div]
    simp only [div_lt_iff₀ hp', le_div_iff₀ hp', Nat.cast_mul, mul_comm (n : ℝ),
      dvd_mul_right, and_true]
    have hndvd (q : ℕ) (hq : q ∈ primesLE k) : ¬ q ∣ p := by
      rw [Nat.prime_dvd_prime_iff_eq (prime_of_mem_primesLE hq) hp]
      exact (lt_of_le_of_lt (le_of_mem_primesLE hq) hlt).ne
    have hrough : (∀ q ∈ primesLE k, ¬ q ∣ n) ↔
        ∀ q ∈ primesLE k, ¬ q ∣ p * n := by
      refine ⟨fun hn q hq hd ↦ ?_, fun hn q hq hd ↦ ?_⟩
      · exact ((prime_of_mem_primesLE hq).dvd_mul.mp hd).elim (hndvd q hq) (hn q hq)
      · exact hn q hq ((prime_of_mem_primesLE hq).dvd_mul.mpr (Or.inr hd))
    rw [hrough]
  unfold num
  congr 1
  symm
  refine card_bij (fun n _ ↦ p * n) (fun n hn ↦ (hmem n).mp hn) ?_ ?_
  · intro m _ n _ heq
    exact mul_right_injective₀ hp.ne_zero heq
  · intro m hm
    obtain ⟨n, rfl⟩ := (mem_filter.mp hm).2
    exact ⟨n, (hmem n).mpr hm, rfl⟩

/-- Let `a ≥ 0`, `h > 0` and `p = k + 1` be prime. Raising the cutoff from `k` to `p`
removes as many survivors from `(a, a + h]` as survive cutoff `k` in `(a/p, (a + h)/p]`. -/
public theorem num_succ (a h : ℝ) (ha : 0 ≤ a) (hh : 0 < h) (k : ℕ)
    (hp : (k + 1).Prime) :
    num a h (k + 1) = num a h k - num (a / (k + 1 : ℕ)) (h / (k + 1 : ℕ)) k := by
  have hfilter : rough a h (k + 1) = (rough a h k).filter (fun n ↦ ¬ (k + 1) ∣ n) := by
    ext n
    simp only [rough, mem_filter, primesLE_succ, ite_eq_left hp, forall_mem_insert]
    tauto
  have hcard : ((#((rough a h k).filter ((k + 1) ∣ ·)) : ℕ) : ℝ) +
      num a h (k + 1) = num a h k := by
    unfold num
    rw [hfilter]
    exact_mod_cast card_filter_add_card_filter_not (s := rough a h k) ((k + 1) ∣ ·)
  rw [num_mul a h ha hh k (k + 1) hp (Nat.lt_succ_self k)] at hcard
  linarith only [hcard]

private lemma num_succ_of_not_prime (a h : ℝ) {k : ℕ} (hp : ¬ (k + 1).Prime) :
    num a h (k + 1) = num a h k := by
  simp [num, rough, primesLE_succ, hp]

/-- The primes at most ten give sieve density `8 / 35`. -/
public theorem density_ten : density 10 = 8 / 35 := by
  have hprimes : primesLE 10 = {2, 3, 5, 7} := by decide
  norm_num [density, hprimes, Finset.prod_insert]

private lemma num_one {a h : ℝ} (hh : 0 ≤ h) :
    num a h 1 = (⌊a + h⌋₊ : ℝ) - ⌊a⌋₊ := by
  have hfloor : ⌊a⌋₊ ≤ ⌊a + h⌋₊ := Nat.floor_mono (le_add_of_nonneg_right hh)
  simp [num, rough, primesLE_one, Nat.cast_sub hfloor]

private lemma num_two_discrepancy (a h : ℝ) (ha : 0 ≤ a) (hh : 0 < h) :
    |num a h 2 - h / 2| ≤ 1 := by
  -- Subtracting the even count leaves the difference of the two shifted floors.
  have hfloor (x : ℝ) (hx : 0 ≤ x) :
      (⌊x⌋₊ : ℝ) - ⌊x / 2⌋₊ = (⌊(x + 1) / 2⌋₊ : ℝ) := by
    rw [Nat.floor_div_ofNat, Nat.floor_div_ofNat, Nat.floor_add_one hx]
    have hnat : ⌊x⌋₊ / 2 + (⌊x⌋₊ + 1) / 2 = ⌊x⌋₊ := by omega
    have hreal : (↑(⌊x⌋₊ / 2) : ℝ) + ↑((⌊x⌋₊ + 1) / 2) = ↑⌊x⌋₊ := by
      exact_mod_cast hnat
    linarith only [hreal]
  rw [num_succ a h ha hh 1 (by decide), num_one hh.le,
    num_one (by positivity : 0 ≤ h / (1 + 1 : ℕ)), ← add_div]
  norm_num only [Nat.reduceAdd, Nat.cast_ofNat]
  have hstart := hfloor a ha
  have hend := hfloor (a + h) (by positivity)
  have hs : 0 ≤ (a + 1) / 2 := by positivity
  have he : 0 ≤ (a + h + 1) / 2 := by positivity
  rw [abs_le]
  constructor <;> linarith only [hstart, hend, Nat.floor_le hs, Nat.floor_le he,
    Nat.lt_floor_add_one ((a + 1) / 2), Nat.lt_floor_add_one ((a + h + 1) / 2)]

private lemma discrepancy_succ {k : ℕ} (hp : (k + 1).Prime) {V E : ℝ}
    (hbound : ∀ a h : ℝ, 0 ≤ a → 0 < h → |num a h k - h * V| ≤ E)
    (a h : ℝ) (ha : 0 ≤ a) (hh : 0 < h) :
    |num a h (k + 1) - h * (V * (1 - 1 / (k + 1 : ℕ)))| ≤ 2 * E := by
  have hp' : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr hp.pos
  have hscale := hbound (a / (k + 1 : ℕ)) (h / (k + 1 : ℕ))
    (div_nonneg ha hp'.le) (_root_.div_pos hh hp')
  obtain ⟨hkeepLo, hkeepHi⟩ := abs_le.mp (hbound a h ha hh)
  obtain ⟨hremoveLo, hremoveHi⟩ := abs_le.mp hscale
  have hdiff : num a h (k + 1) - h * (V * (1 - 1 / (k + 1 : ℕ))) =
      (num a h k - h * V) -
        (num (a / (k + 1 : ℕ)) (h / (k + 1 : ℕ)) k - (h / (k + 1 : ℕ)) * V) := by
    rw [num_succ a h ha hh k hp]
    ring
  rw [hdiff, abs_le]
  constructor <;> linarith only [hkeepLo, hkeepHi, hremoveLo, hremoveHi]

private lemma num_ten_discrepancy (a h : ℝ) (ha : 0 ≤ a) (hh : 0 < h) :
    |num a h 10 - h * (8 / 35)| ≤ 8 := by
  have htwo (a h : ℝ) (ha : 0 ≤ a) (hh : 0 < h) :
      |num a h 2 - h * (1 / 2)| ≤ 1 := by
    simpa only [div_eq_mul_inv, one_mul] using num_two_discrepancy a h ha hh
  have hfour (a h : ℝ) (ha : 0 ≤ a) (hh : 0 < h) :
      |num a h 4 - h * (1 / 3)| ≤ 2 := by
    rw [num_succ_of_not_prime a h (k := 3) (by decide)]
    convert discrepancy_succ (k := 2) (by decide) htwo a h ha hh using 2 <;> norm_num
  have hsix (a h : ℝ) (ha : 0 ≤ a) (hh : 0 < h) :
      |num a h 6 - h * (4 / 15)| ≤ 4 := by
    rw [num_succ_of_not_prime a h (k := 5) (by decide)]
    convert discrepancy_succ (k := 4) (by decide) hfour a h ha hh using 2 <;> norm_num
  rw [num_succ_of_not_prime a h (k := 9) (by decide),
    num_succ_of_not_prime a h (k := 8) (by decide),
    num_succ_of_not_prime a h (k := 7) (by decide)]
  convert discrepancy_succ (k := 6) (by decide) hsix a h ha hh using 2 <;> norm_num

private lemma exp_nat_lower (n : ℕ) : (2.718 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
  rw [← mul_one (n : ℝ), Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) n

private lemma num_ten_cap (a h : ℝ) (ha : 0 ≤ a) (hh : 1 < h)
    (hlog_le : Real.log h ≤ 11) : Real.log h * num a h 10 ≤ 5.7 * 0.585 * h := by
  have hh0 : 0 < h := by linarith
  have hlog := Real.log_pos hh
  by_cases h3 : Real.log h ≤ 3
  · have hcard : num a h 10 ≤ num a h 2 := by
      apply Nat.cast_le.mpr
      apply card_le_card
      intro n hn
      rw [rough, mem_filter] at hn ⊢
      exact ⟨hn.1, fun q hq ↦ hn.2 q (primesLE_mono (by decide : 2 ≤ 10) hq)⟩
    have hodd := (abs_le.mp (num_two_discrepancy a h ha hh0)).2
    have hratio := Real.two_mul_le_exp (x := Real.log h)
    rw [Real.exp_log hh0] at hratio
    calc
      _ ≤ Real.log h * (h / 2 + 1) :=
        mul_le_mul_of_nonneg_left (by linarith only [hcard, hodd]) hlog.le
      _ ≤ 5.7 * 0.585 * h := by
        linarith only [hratio, mul_le_mul_of_nonneg_right h3 hh0.le, hh0.le]
  have hu := (abs_le.mp (num_ten_discrepancy a h ha hh0)).2
  have hbound {L C : ℝ} (hL : Real.log h ≤ L) (hC : 0 ≤ C) (hCh : 8 ≤ C * h)
      (hconst : L * (8 / 35 + C) ≤ 5.7 * 0.585) :
      Real.log h * num a h 10 ≤ 5.7 * 0.585 * h := calc
    _ ≤ Real.log h * ((8 / 35 + C) * h) :=
      mul_le_mul_of_nonneg_left (by linarith only [hu, hCh]) hlog.le
    _ = (Real.log h * (8 / 35 + C)) * h := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hL (by positivity)).trans hconst) hh0.le
  by_cases h5 : Real.log h ≤ 5
  · have h20 : (20 : ℝ) ≤ h := calc
      _ ≤ (2.718 : ℝ) ^ 3 := by norm_num
      _ ≤ Real.exp 3 := exp_nat_lower 3
      _ ≤ h := by
        rw [← Real.exp_log hh0]
        exact Real.exp_le_exp.mpr (le_of_not_ge h3)
    exact hbound (C := 8 / 20) h5 (by norm_num) (by linarith only [h20]) (by norm_num)
  · have h140 : (140 : ℝ) ≤ h := calc
      _ ≤ (2.718 : ℝ) ^ 5 := by norm_num
      _ ≤ Real.exp 5 := exp_nat_lower 5
      _ ≤ h := by
        rw [← Real.exp_log hh0]
        exact Real.exp_le_exp.mpr (le_of_not_ge h5)
    exact hbound (C := 8 / 140) hlog_le (by norm_num) (by linarith only [h140]) (by norm_num)

/-- For `a ≥ 0` and `h > 1`, the survivor count in `(a, a + h]` satisfies `SieveEstimate`
at cutoff ten, with density `density 10` and scale `height 10`. -/
public theorem sieve_start (a h : ℝ) (ha : 0 ≤ a) (hh : 1 < h) :
    SieveEstimate (density 10) (height 10) h (num a h 10) := by
  have hh0 : 0 < h := by linarith
  have hlog := Real.log_pos hh
  have hpow : Real.log h ^ 4 ≤ 16 * h := by
    have hl : Real.log h / 2 ≤ Real.exp (Real.log h / 4) := by
      linarith only [Real.two_mul_le_exp (x := Real.log h / 4)]
    have hexp : Real.exp (Real.log h / 4) ^ 4 = h := by
      rw [← Real.exp_nat_mul]
      convert Real.exp_log hh0 using 2
      push_cast
      ring
    calc
      _ = 16 * (Real.log h / 2) ^ 4 := by ring
      _ ≤ 16 * Real.exp (Real.log h / 4) ^ 4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl 4) (by norm_num)
      _ = _ := by rw [hexp]
  have herror : 8 ≤ h * (8 / 35) * (104 * ((0.585 / (8 / 35)) / Real.log h) ^ 4) := by
    rw [div_pow, ← mul_div_assoc 104, ← mul_div_assoc (h * (8 / 35)),
      le_div_iff₀ (pow_pos hlog 4)]
    linarith only [hpow, hh0.le]
  obtain ⟨hlo, hhi⟩ := abs_le.mp (num_ten_discrepancy a h ha hh0)
  unfold SieveEstimate height
  rw [density_ten]
  refine ⟨?_, ?_, fun hcap ↦ num_ten_cap a h ha hh (by linarith only [hcap])⟩
  · nlinarith only [hlo, herror]
  · nlinarith only [hhi, herror]

end Nat.SquareInterval
