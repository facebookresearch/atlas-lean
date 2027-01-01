/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GapCover.PrimeMoments
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Prime counts in wide intervals

For sufficiently large `R`, bound the prime count on intervals between the
hundredth and two hundredth powers of `R`. The lower bound for an interval
requires the upper endpoint to be at least a hundred times the lower one.
-/

open Finset Real Filter

namespace MathlibExt.NumberTheory.GapCover

/-- The parameter `R` exceeds one. For every `n` from `R¹⁰⁰` through `R²⁰⁰`, the prime
count up to `n` times `log R` lies between `n/400` and `n/25`. -/
public structure RangeCounts (R : ℕ) : Prop where
  pos : 1 < R
  lower : ∀ n : ℕ, R ^ 100 ≤ n → n ≤ R ^ 200 →
    (n : ℝ) ≤ 400 * log R * n.primesLE.card
  upper : ∀ n : ℕ, R ^ 100 ≤ n → n ≤ R ^ 200 →
    100 * log R * n.primesLE.card ≤ 4 * (n : ℝ)

/-- The bounds of `RangeCounts` hold for every sufficiently large `R`. -/
public theorem eventually_rangeCounts : ∀ᶠ R : ℕ in atTop, RangeCounts R := by
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Chebyshev.eventually_primeCounting_le (by norm_num : (0 : ℝ) < 1))
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 4] with R hr hR
  have hr' : 1 < R := by omega
  have hnr (n : ℕ) (hn : R ^ 100 ≤ n) : R ≤ n := (Nat.le_self_pow (by decide) R).trans hn
  refine ⟨hr', ?_, ?_⟩
  · intro n hn hn'
    have h4 := hR.trans (hnr n hn)
    have hl : 0 < log n := log_pos (by exact_mod_cast (by omega : 1 < n))
    have h₁ := (div_le_iff₀ hl).mp (Chebyshev.pi_ge_of_four_le h4)
    have h₂ : log n ≤ 200 * log R := by
      have ht := log_le_log (by positivity : 0 < (n : ℝ))
        (by exact_mod_cast hn' : (n : ℝ) ≤ (R : ℝ) ^ 200)
      rw [log_pow] at ht
      simpa using ht
    rw [Nat.primesLE_card_eq_primeCounting]
    linarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) n.primeCounting),
      mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) n),
      Nat.cast_nonneg (α := ℝ) n]
  · intro n hn _
    have h4 := hR.trans (hnr n hn)
    have hl : 0 < log n := log_pos (by exact_mod_cast (by omega : 1 < n))
    have he := hN n (hr.trans (hnr n hn))
    simp only [Nat.floor_natCast] at he
    have h₁ := (le_div_iff₀ hl).mp he
    have h₂ : 100 * log R ≤ log n := by
      have ht := log_le_log (by positivity : 0 < (R : ℝ) ^ 100)
        (by exact_mod_cast hn : (R : ℝ) ^ 100 ≤ n)
      rw [log_pow] at ht
      simpa using ht
    rw [Nat.primesLE_card_eq_primeCounting]
    linarith [mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) n.primeCounting),
      mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4))
        (Nat.cast_nonneg (α := ℝ) n)]

variable {R a b : ℕ}

/-- Given `RangeCounts R` and `b` between `R¹⁰⁰` and `R²⁰⁰`, the number of
primes in `(a,b]` times `log R` is at most `b/25` for every `a`. -/
public lemma RangeCounts.band_upper (H : RangeCounts R) (a : ℕ)
    (hb : R ^ 100 ≤ b) (hb' : b ≤ R ^ 200) :
    log R * (gapPrimes a b).card ≤ (b : ℝ) / 25 := by
  have hl := log_natCast_nonneg R
  have hc : ((gapPrimes a b).card : ℝ) ≤ b.primesLE.card :=
    Nat.cast_le.mpr (card_le_card sdiff_subset)
  linarith [H.upper b hb hb', mul_le_mul_of_nonneg_left hc hl]

/-- Given `RangeCounts R` and `R¹⁰⁰ ≤ a`, `100 a ≤ b ≤ R²⁰⁰`, the number of
primes in `(a,b]` times `log R` is at least `b/500`. -/
public lemma RangeCounts.band_lower (H : RangeCounts R) (ha : R ^ 100 ≤ a)
    (hab : 100 * a ≤ b) (hb : b ≤ R ^ 200) :
    (b : ℝ) / 500 ≤ log R * (gapPrimes a b).card := by
  have hab' : a ≤ b := by omega
  have hs := Nat.primesLE_mono hab'
  rw [gapPrimes, card_sdiff_of_subset hs, Nat.cast_sub (card_le_card hs)]
  linarith [H.lower b (ha.trans hab') hb, H.upper a ha (hab'.trans hb),
    show 100 * (a : ℝ) ≤ b by exact_mod_cast hab, Nat.cast_nonneg (α := ℝ) b]

/-- Under the hypotheses of `RangeCounts.band_lower`, namely `RangeCounts R`, `R¹⁰⁰ ≤ a`
and `100 a ≤ b ≤ R²⁰⁰`, one has `b + 1 ≤ 100² log (R² + 1) |gapPrimes a b|`. -/
public lemma RangeCounts.dense (H : RangeCounts R) (ha : R ^ 100 ≤ a)
    (hab : 100 * a ≤ b) (hb : b ≤ R ^ 200) :
    (b : ℝ) + 1 ≤ 100 ^ 2 * log ((R : ℝ) ^ 2 + 1) * (gapPrimes a b).card := by
  have hr := H.pos
  have hr' : 1 ≤ (R : ℝ) := by exact_mod_cast hr.le
  have hl := log_le_log (by positivity : 0 < (R : ℝ))
    (show (R : ℝ) ≤ (R : ℝ) ^ 2 + 1 by nlinarith)
  have h₁ : 1 ≤ (b : ℝ) := by
    have : 1 ≤ R ^ 100 := one_le_pow₀ hr.le
    exact_mod_cast (by omega : 1 ≤ b)
  linarith [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) (gapPrimes a b).card),
    H.band_lower ha hab hb]

end MathlibExt.NumberTheory.GapCover
