/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Bounds on the closed-form cuckoo threshold constants for three and four hash functions

Fountoulakis and Panagiotou give the load threshold of $d$-ary cuckoo hashing, for $d \ge 3$, as
$\xi / (d (1 - e^{-\xi})^{d - 1})$, where $\xi > 0$ solves
$d = \xi (e^{\xi} - 1) / (e^{\xi} - 1 - \xi)$. This file bounds this closed-form number: for every
positive root of the equation, it lies within $0.0005$ of $0.918$ for $d = 3$ and of $0.977$ for
$d = 4$.

## References

* [N. Fountoulakis and K. Panagiotou, *Sharp Load Thresholds for Cuckoo Hashing*
  (arXiv:0910.5147v1, Theorem 1.1, pp. 2–3)][fountoulakis2009sharp]
-/

public section

namespace Cslib.Algorithms.Lean.DAryCuckooHashing

open Real

/-- For $s \le 1$ and $u \ge 0$, $(s - u) e^u \le s$. -/
private theorem sub_mul_exp_le {s u : ℝ} (hs1 : s ≤ 1) (hu : 0 ≤ u) :
    (s - u) * exp u ≤ s := by
  have h1 := one_sub_le_exp_neg u
  have hle : exp (-u) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have h2 : s - u ≤ s * exp (-u) := by
    rcases le_or_gt 0 s with hs0 | hs0
    · nlinarith
    · nlinarith [exp_pos (-u)]
  calc (s - u) * exp u ≤ s * exp (-u) * exp u :=
        mul_le_mul_of_nonneg_right h2 (exp_pos u).le
    _ = s := by rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]

/-- $e^2 < 7.38906$. -/
private theorem exp_two_lt : exp 2 < 738906 / 100000 := by
  have h : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
  have he := exp_one_lt_d9
  have he0 := exp_pos 1
  rw [h]
  nlinarith

/-- $e^3 < 20.0856$. -/
private theorem exp_three_lt : exp 3 < 200856 / 10000 := by
  have h : exp 3 = exp 2 * exp 1 := by rw [← exp_add]; norm_num
  have h2 := exp_two_lt
  have he := exp_one_lt_d9
  have he0 := exp_pos 1
  have h20 := exp_pos 2
  rw [h]
  nlinarith

/-- $e^{2.154} < 8.625$. -/
private theorem exp_two_point_one_five_four_lt : exp (2154 / 1000) < 8625 / 1000 := by
  have h : exp (2154 / 1000) = exp 2 * exp (154 / 1000) := by rw [← exp_add]; norm_num
  have hb := exp_bound' (x := 154 / 1000) (by norm_num) (by norm_num) (n := 4) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at hb
  have h2 := exp_two_lt
  have h20 := exp_pos 2
  have hr0 := exp_pos (154 / 1000)
  rw [h]
  nlinarith

/-- $e^{3.6} < 37$. -/
private theorem exp_three_point_six_lt : exp (36 / 10) < 37 := by
  have h : exp (36 / 10) = exp 3 * exp (6 / 10) := by rw [← exp_add]; norm_num
  have hb := exp_bound' (x := 6 / 10) (by norm_num) (by norm_num) (n := 5) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at hb
  have h3 := exp_three_lt
  have h30 := exp_pos 3
  have hr0 := exp_pos (6 / 10)
  rw [h]
  nlinarith

/-- For $0 < x \le 2.146$, $3 + 2x < (3 - x) e^x$. -/
private theorem lower_three {x : ℝ} (hx : 0 < x) (hxa : x ≤ 2146 / 1000) :
    3 + 2 * x < (3 - x) * exp x := by
  have hS := sum_le_exp_of_nonneg hx.le 12
  norm_num [Finset.sum_range_succ, Nat.factorial] at hS
  have hk : ∀ k : ℕ, x ^ k ≤ (2146 / 1000) ^ k := fun k => pow_le_pow_left₀ hx.le hxa k
  have hT : 0 < 1 / 2 - (x ^ 2 / 24 + 2 * x ^ 3 / 120 + 3 * x ^ 4 / 720 + 4 * x ^ 5 / 5040 +
      5 * x ^ 6 / 40320 + 6 * x ^ 7 / 362880 + 7 * x ^ 8 / 3628800 + 8 * x ^ 9 / 39916800 +
      x ^ 10 / 39916800) := by
    have := hk 2; have := hk 3; have := hk 4; have := hk 5; have := hk 6; have := hk 7
    have := hk 8; have := hk 9; have := hk 10
    norm_num at *
    linarith
  have h3x : 0 ≤ 3 - x := by linarith
  have hpos := mul_pos (pow_pos hx 2) hT
  nlinarith [mul_le_mul_of_nonneg_left hS h3x]

/-- For $0 < x \le 3.591$, $4 + 3x < (4 - x) e^x$. -/
private theorem lower_four {x : ℝ} (hx : 0 < x) (hxa : x ≤ 3591 / 1000) :
    4 + 3 * x < (4 - x) * exp x := by
  have hS := sum_le_exp_of_nonneg hx.le 16
  norm_num [Finset.sum_range_succ, Nat.factorial] at hS
  have hk : ∀ k : ℕ, x ^ k ≤ (3591 / 1000) ^ k := fun k => pow_le_pow_left₀ hx.le hxa k
  set R : ℝ := x ^ 2 / 120 + 2 * x ^ 3 / 720 + 3 * x ^ 4 / 5040 + 4 * x ^ 5 / 40320 +
      5 * x ^ 6 / 362880 + 6 * x ^ 7 / 3628800 + 7 * x ^ 8 / 39916800 +
      8 * x ^ 9 / 479001600 + 9 * x ^ 10 / 6227020800 + 10 * x ^ 11 / 87178291200 +
      11 * x ^ 12 / 1307674368000 + x ^ 13 / 1307674368000 with hR
  have hRa : R ≤ (3591 / 1000) ^ 2 / 120 + 2 * (3591 / 1000) ^ 3 / 720 +
      3 * (3591 / 1000) ^ 4 / 5040 + 4 * (3591 / 1000) ^ 5 / 40320 +
      5 * (3591 / 1000) ^ 6 / 362880 + 6 * (3591 / 1000) ^ 7 / 3628800 +
      7 * (3591 / 1000) ^ 8 / 39916800 + 8 * (3591 / 1000) ^ 9 / 479001600 +
      9 * (3591 / 1000) ^ 10 / 6227020800 + 10 * (3591 / 1000) ^ 11 / 87178291200 +
      11 * (3591 / 1000) ^ 12 / 1307674368000 + (3591 / 1000) ^ 13 / 1307674368000 := by
    have := hk 2; have := hk 3; have := hk 4; have := hk 5; have := hk 6; have := hk 7
    have := hk 8; have := hk 9; have := hk 10; have := hk 11; have := hk 12; have := hk 13
    rw [hR]
    linarith
  have hc : 0 < 1000 / 3591 + 1 / 6 - R := by
    norm_num at hRa
    linarith
  have hx2 : x ^ 3 * (1000 / 3591) ≤ x ^ 2 := by
    have : x ^ 3 * (1000 / 3591) = x ^ 2 * (x * (1000 / 3591)) := by ring
    rw [this]
    have : x * (1000 / 3591) ≤ 1 := by linarith
    nlinarith [pow_pos hx 2]
  have hpos := mul_pos (pow_pos hx 3) hc
  have h4x : 0 ≤ 4 - x := by linarith
  have hkey : (4 - x) * (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 +
      x ^ 7 / 5040 + x ^ 8 / 40320 + x ^ 9 / 362880 + x ^ 10 / 3628800 + x ^ 11 / 39916800 +
      x ^ 12 / 479001600 + x ^ 13 / 6227020800 + x ^ 14 / 87178291200 +
      x ^ 15 / 1307674368000) - (4 + 3 * x) = x ^ 2 + x ^ 3 / 6 - x ^ 3 * R := by
    rw [hR]; ring
  nlinarith [mul_le_mul_of_nonneg_left hS h4x]

/-- **Bounds on the closed-form threshold constants for three and four hash functions.** Write
$e^{t}$ for the real exponential function. For every real number $\xi > 0$ with
$3 = \xi (e^{\xi} - 1) / (e^{\xi} - 1 - \xi)$, the number $c_3^* = \xi / (3 (1 - e^{-\xi})^{2})$
satisfies $|c_3^* - 0.918| < 0.0005$. For every real number $\xi > 0$ with
$4 = \xi (e^{\xi} - 1) / (e^{\xi} - 1 - \xi)$, the number $c_4^* = \xi / (4 (1 - e^{-\xi})^{3})$
satisfies $|c_4^* - 0.977| < 0.0005$.

Source: derived here, after [N. Fountoulakis and K. Panagiotou, *Sharp Load Thresholds for Cuckoo
Hashing* (arXiv:0910.5147v1, Theorem 1.1, pp. 2–3)][fountoulakis2009sharp], for the equation and
the constant. -/
theorem load_threshold_three_four :
    (∀ ξ : ℝ, 0 < ξ → (3 : ℝ) = ξ * (exp ξ - 1) / (exp ξ - 1 - ξ) →
      |ξ / (3 * (1 - exp (-ξ)) ^ 2) - 0.918| < 0.0005) ∧
    ∀ ξ : ℝ, 0 < ξ → (4 : ℝ) = ξ * (exp ξ - 1) / (exp ξ - 1 - ξ) →
      |ξ / (4 * (1 - exp (-ξ)) ^ 3) - 0.977| < 0.0005 := by
  refine ⟨fun ξ hξ h => ?_, fun ξ hξ h => ?_⟩
  · have hden : 0 < exp ξ - 1 - ξ := by linarith [add_one_lt_exp hξ.ne']
    have hE : (3 - ξ) * exp ξ = 3 + 2 * ξ := by
      field_simp at h
      linarith
    have ha : 2146 / 1000 < ξ := by
      by_contra hle
      have := lower_three hξ (not_lt.mp hle)
      linarith
    have hb : ξ < 2154 / 1000 := by
      by_contra hle
      have hu : 0 ≤ ξ - 2154 / 1000 := by linarith [not_lt.mp hle]
      have hs := sub_mul_exp_le (s := 3 - 2154 / 1000) (by norm_num) hu
      have hsplit : exp ξ = exp (2154 / 1000) * exp (ξ - 2154 / 1000) := by
        rw [← exp_add]; ring_nf
      have hlt := exp_two_point_one_five_four_lt
      have hpos := exp_pos (2154 / 1000)
      have : (3 - ξ) * exp ξ ≤ exp (2154 / 1000) * (3 - 2154 / 1000) := by
        rw [hsplit]
        have : (3 - ξ) = (3 - 2154 / 1000) - (ξ - 2154 / 1000) := by ring
        rw [this]
        nlinarith [mul_le_mul_of_nonneg_left hs hpos.le]
      nlinarith
    have h3ξ : 0 < 3 - ξ := by linarith
    have hexp : exp (-ξ) = (3 - ξ) / (3 + 2 * ξ) := by
      rw [exp_neg]
      field_simp
      linarith
    have hc : ξ / (3 * (1 - exp (-ξ)) ^ 2) = (3 + 2 * ξ) ^ 2 / (27 * ξ) := by
      have hξ0 : ξ ≠ 0 := hξ.ne'
      have h32 : 3 + 2 * ξ ≠ 0 := by positivity
      rw [hexp, one_sub_div h32]
      have : 3 + 2 * ξ - (3 - ξ) = 3 * ξ := by ring
      rw [this]
      field_simp
      ring
    rw [hc, abs_lt]
    constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ (by positivity)]
      nlinarith
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)]
      nlinarith
  · have hden : 0 < exp ξ - 1 - ξ := by linarith [add_one_lt_exp hξ.ne']
    have hE : (4 - ξ) * exp ξ = 4 + 3 * ξ := by
      field_simp at h
      linarith
    have ha : 3591 / 1000 < ξ := by
      by_contra hle
      have := lower_four hξ (not_lt.mp hle)
      linarith
    have hb : ξ < 36 / 10 := by
      by_contra hle
      have hu : 0 ≤ ξ - 36 / 10 := by linarith [not_lt.mp hle]
      have hs := sub_mul_exp_le (s := 4 - 36 / 10) (by norm_num) hu
      have hsplit : exp ξ = exp (36 / 10) * exp (ξ - 36 / 10) := by
        rw [← exp_add]; ring_nf
      have hlt := exp_three_point_six_lt
      have hpos := exp_pos (36 / 10)
      have : (4 - ξ) * exp ξ ≤ exp (36 / 10) * (4 - 36 / 10) := by
        rw [hsplit]
        have : (4 - ξ) = (4 - 36 / 10) - (ξ - 36 / 10) := by ring
        rw [this]
        nlinarith [mul_le_mul_of_nonneg_left hs hpos.le]
      nlinarith
    have h4ξ : 0 < 4 - ξ := by linarith
    have hexp : exp (-ξ) = (4 - ξ) / (4 + 3 * ξ) := by
      rw [exp_neg]
      field_simp
      linarith
    have hc : ξ / (4 * (1 - exp (-ξ)) ^ 3) = (4 + 3 * ξ) ^ 3 / (256 * ξ ^ 2) := by
      have hξ0 : ξ ≠ 0 := hξ.ne'
      have h43 : 4 + 3 * ξ ≠ 0 := by positivity
      rw [hexp, one_sub_div h43]
      have : 4 + 3 * ξ - (4 - ξ) = 4 * ξ := by ring
      rw [this]
      field_simp
      ring
    rw [hc, abs_lt]
    constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ (by positivity)]
      nlinarith [mul_pos hξ hξ]
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)]
      nlinarith [mul_pos hξ hξ]

end Cslib.Algorithms.Lean.DAryCuckooHashing
