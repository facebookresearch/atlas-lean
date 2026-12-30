/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GapCover.CoverLength
public import MathlibExt.NumberTheory.GapCover.PrimeRanges
public import MathlibExt.NumberTheory.GapCover.SiftBounds
import Mathlib.Tactic

/-!
# Counting the uncovered integers

The prime counts supply a lower bound on the score threshold and enough
primes to cover the exceptions. With counts multiplied by `log R`, the
smooth integers, extra primes below the target interval, missed targets,
and loss from normalization cost at most `1, 1, 3, 1` units of `R¹⁰⁰`,
respectively.
-/

open Real

namespace MathlibExt.NumberTheory.GapCover

variable {M ε A D σ X T y h P Q U k : ℝ}

private lemma cost_bound (ha : 0 < A) (hd : A ≤ D) (hs : 0 ≤ σ)
    (hx : 0 ≤ X) (hk : 0 ≤ k) (he : 0 ≤ ε) (he₁ : 16 * ε ≤ 1 / A)
    (he₂ : 8 * ε * k ≤ 1) (hp : T * P ≤ 4 * X) (hq : T * Q ≤ y)
    (hu : T * U ≤ h) (hy : σ * y ≤ A * X) (hh : σ * h ≤ X) :
    T * (σ * U + σ * Q * (1 / A + exp (-D) + 16 * ε) + 2 * ε * k * P) ≤ 5 * X := by
  have hexp : exp (-D) ≤ 1 / A := by
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le ha (hd.trans (by linarith [add_one_le_exp D]))
  have h₁ : σ * (T * U) ≤ X := (mul_le_mul_of_nonneg_left hu hs).trans hh
  have h₂ : σ * (T * Q) * (1 / A + exp (-D) + 16 * ε) ≤ 3 * X := by
    calc
      _ ≤ A * X * (1 / A + exp (-D) + 16 * ε) :=
        mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hq hs).trans hy) (by positivity)
      _ ≤ A * X * (3 * (1 / A)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by field_simp
  linarith [mul_le_mul_of_nonneg_left hp (show 0 ≤ 2 * ε * k by positivity),
    mul_le_mul_of_nonneg_right he₂ hx]

private lemma score_bound (ha : 0 < A) (hd : 0 < D) (hy : 0 < y)
    (hs : σ * y ≤ A * X) (hp : X / 5 ≤ T * P) :
    2 * D * σ ≤ 640 * D * A * T * P / (64 * y) := by
  apply (le_div_iff₀ (by positivity : 0 < 64 * y)).mpr
  linarith [mul_le_mul_of_nonneg_left hs hd.le,
    mul_le_mul_of_nonneg_left hp (show 0 ≤ D * A by positivity)]

/-- Assume `RangeCounts R`, `SiftBounds R M` and `LengthBounds C A H R y` with `M ≥ 8`,
`A = 3000 M² (C+1)`, `C > 0` and `H ≥ 1`. Take `D ≥ A` and nonnegative `ε` with `16 ε ≤ 1/A`
and `8 ε k ≤ 1`. Write `X = R¹⁰⁰`, `σ = survival (siftPrimes R)` and let `P, U, Q` be the
prime sets in `(X,100X]`, `(X,HX]` and `(HX,y]`. Then `2Dσ ≤ 640 D A log R |P| / (64 y)`.
The number of positive integers up to `y` with all prime factors at most `siftEnd (log R)`,
plus `σ |U| + σ |Q| (1/A + exp(-D) + 16 ε) + 2 ε k |P|`, is at most the number of primes
in `(100X,10000X]`. -/
public theorem cover_budget {C : ℝ} {R H k y : ℕ} (hc : RangeCounts R)
    (hm : 8 ≤ M) (hb : SiftBounds R M) (hC : 0 < C) (ha : A = 3000 * M ^ 2 * (C + 1))
    (hH : 1 ≤ H) (hl : LengthBounds C A H R y) (hd : A ≤ D) (he : 0 ≤ ε)
    (he₁ : 16 * ε ≤ 1 / A) (he₂ : 8 * ε * k ≤ 1) :
    let P := gapPrimes (R ^ 100) (100 * R ^ 100)
    let Q := gapPrimes (H * R ^ 100) y
    let U := gapPrimes (R ^ 100) (H * R ^ 100)
    let σ := survival (siftPrimes R)
    2 * D * σ ≤ 640 * D * A * log R * P.card / (64 * y) ∧
      ((Nat.smoothNumbersUpTo y (siftEnd (log R) + 1)).card : ℝ) +
        (σ * U.card + σ * Q.card * (1 / A + exp (-D) + 16 * ε) +
          2 * ε * k * P.card) ≤ (gapPrimes (100 * R ^ 100) (10000 * R ^ 100)).card := by
  have hR : 1 < (R : ℝ) := by exact_mod_cast hc.pos
  have ht := log_pos hR
  have hM : 0 < M := by linarith
  have hA : 0 < A := by rw [ha]; positivity
  have hs : 0 ≤ survival (siftPrimes R) := le_trans (by positivity) hb.lower
  have hh : R ^ 100 ≤ H * R ^ 100 := Nat.le_mul_of_pos_left _ hH
  have hh' : H * R ^ 100 ≤ y := by have := hl.lower; omega
  have hy : R ^ 100 ≤ y := hh.trans hh'
  have hy' : (0 : ℝ) < y := lt_of_lt_of_le (by have := hc.pos; positivity)
    (Nat.cast_le.mpr hy)
  have hu : survival (siftPrimes R) * y ≤ A * (R : ℝ) ^ 100 := by
    refine (mul_le_mul_of_nonneg_left hl.rounded hs).trans ?_
    rw [ha]
    linarith [mul_le_mul_of_nonneg_right hb.upper (by positivity :
      0 ≤ (C + 1) * (R : ℝ) ^ 100)]
  have hu' : survival (siftPrimes R) * ↑(H * R ^ 100) ≤ (R : ℝ) ^ 100 := by
    apply le_of_mul_le_mul_left _ hA
    linarith [mul_le_mul_of_nonneg_left hl.extra hs]
  have hv : R ^ 100 ≤ 100 * R ^ 100 := by omega
  have hv' : 100 * R ^ 100 ≤ R ^ 200 := by have := hl.reserve; omega
  have hp := hc.band_lower le_rfl le_rfl hv'
  have hp' := hc.band_upper (R ^ 100) hv hv'
  have hq := hc.band_upper (H * R ^ 100) hy hl.upper
  have he' := hc.band_upper (R ^ 100) hh (hh'.trans hl.upper)
  have hr := hc.band_lower hv (by rw [← mul_assoc]; exact le_rfl) hl.reserve
  push_cast at hp hp' hr
  refine ⟨score_bound hA (hA.trans_le hd) hy' hu (by linarith), ?_⟩
  have h := cost_bound hA hd hs (by positivity) (Nat.cast_nonneg k) he he₁ he₂
    (show log R * (gapPrimes (R ^ 100) (100 * R ^ 100)).card ≤ 4 * (R : ℝ) ^ 100 by
      linarith)
    (hq.trans (by linarith)) (he'.trans (by linarith [Nat.cast_nonneg (α := ℝ) (H * R ^ 100)]))
    hu hu'
  apply le_of_mul_le_mul_left _ ht
  rw [mul_add]
  exact (add_le_add (hb.smooth y hy hl.smooth) h).trans
    (by linarith [show 0 ≤ (R : ℝ) ^ 100 by positivity])

end MathlibExt.NumberTheory.GapCover
