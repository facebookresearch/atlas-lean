/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.PrimeWalkLaplace.LaplacePeriodicTail
import Mathlib.Tactic

/-!
# Finite differences and Dirichlet convolution

Multiplication of the indices turns the difference weight into a binomial in the two
individual weights. This gives a triangular system for moments of a convolution factor.
-/

open Finset LSeries
open scoped LSeries.notation

namespace MathlibExt.Combinatorics.PrimeWalk

variable {s h : ℝ} {f g : ℕ → ℂ}

/-- If both L-series are absolutely convergent at a complex argument and a multiplier
has norm at most one, summing the product of the terms with the multiplier at the product
of their indices gives the correspondingly weighted sum for the convolution. -/
public theorem weighted_convolution {z : ℂ} (hf : LSeriesSummable f z) (hg : LSeriesSummable g z)
    (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 1) :
    HasSum (fun p : ℕ × ℕ => w (p.1 * p.2) * (term f z p.1 * term g z p.2))
      (∑' n, w n * term (f ⍟ g) z n) := by
  have hs := summable_mul_of_summable_norm hf.norm hg.norm
  have ht : Summable fun p : ℕ × ℕ => w (p.1 * p.2) * (term f z p.1 * term g z p.2) := by
    refine hs.norm.of_norm_bounded fun p => ?_
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hw _)
  have he := (ht.hasSum.tsum_fiberwise (fun p : ℕ × ℕ => p.1 * p.2)).tsum_eq
  convert ht.hasSum using 1
  rw [← he]
  apply tsum_congr
  intro n
  rw [term_convolution', ← tsum_mul_left]
  exact tsum_congr fun p => by rw [show p.val.1 * p.val.2 = n from p.property]

private lemma expand_weight (hs : 0 < s) (hh : 0 ≤ h) (j m n : ℕ) :
    ((1 - ((m * n : ℕ) : ℝ) ^ (-h)) ^ j : ℝ) * (term f s m * term g s n) =
      ∑ i ∈ range (j + 1), (j.choose i : ℂ) *
        ((weight s h i m * f m) * (weight (s + i * h) h (j - i) n * g n)) := by
  have e : 1 - ((m * n : ℕ) : ℝ) ^ (-h) =
      (1 - (m : ℝ) ^ (-h)) * (n : ℝ) ^ (-h) + (1 - (n : ℝ) ^ (-h)) := by
    rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
    ring
  rw [e, add_pow, Complex.ofReal_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [← weight_term hs h, ← weight_term hs h]
  have hw : weight (s + i * h) h (j - i) n = weight s h (j - i) n * ((n : ℝ) ^ (-h)) ^ i := by
    unfold weight
    rw [Real.rpow_add_of_nonneg (Nat.cast_nonneg n) hs.le
      (mul_nonneg (Nat.cast_nonneg i) hh), mul_comm (i : ℝ) h,
      Real.rpow_mul_natCast (Nat.cast_nonneg n), Real.rpow_neg (Nat.cast_nonneg n), inv_pow]
    ring
  rw [hw, mul_pow]
  simp only [weight, pow_zero, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_natCast]
  ring

/-- If both L-series converge absolutely at a real `s > 0`, then the order-`j` moment of
the convolution with step `h ≥ 0` is the binomial sum of products of moments with the
exponent of the second factor shifted by `i h`. -/
public theorem moment_convolution (hs : 0 < s) (hh : 0 ≤ h) (j : ℕ)
    (hf : LSeriesSummable f s) (hg : LSeriesSummable g s) :
    moment (f ⍟ g) s h j =
      ∑ i ∈ range (j + 1), (j.choose i : ℂ) *
        (moment f s h i * moment g (s + i * h) h (j - i)) := by
  let w (n : ℕ) : ℂ := ↑((1 - (n : ℝ) ^ (-h)) ^ j)
  have hw (n : ℕ) : ‖w n‖ ≤ 1 := by
    have hb := weight_bounds 0 hh j n
    simp only [weight, Real.rpow_zero, div_one] at hb
    simpa only [w, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb.1] using hb.2
  have he : moment (f ⍟ g) s h j = ∑' n, w n * term (f ⍟ g) s n := by
    refine tsum_congr fun n => ?_
    rw [← weight_term hs h]
    simp [weight, w, div_eq_mul_inv, mul_assoc]
  rw [he, ← (weighted_convolution hf hg w hw).tsum_eq]
  let A (i m : ℕ) := (weight s h i m : ℂ) * f m
  let B (i n : ℕ) := (weight (s + i * h) h (j - i) n : ℂ) * g n
  have hA (i : ℕ) : Summable (A i) := summable_weight hs hh i hf
  have hB (i : ℕ) : Summable (B i) := by
    apply summable_weight (by positivity) hh
    apply hg.of_re_le_re
    rw [Complex.ofReal_re, Complex.ofReal_re]
    exact le_add_of_nonneg_right (by positivity)
  let W (i : ℕ) (p : ℕ × ℕ) := (j.choose i : ℂ) * (A i p.1 * B i p.2)
  have hW (i : ℕ) (_ : i ∈ range (j + 1)) : Summable (W i) :=
    (summable_mul_of_summable_norm (hA i).norm (hB i).norm).mul_left _
  refine (tsum_congr (g := fun p : ℕ × ℕ => ∑ i ∈ range (j + 1), W i p)
    (fun p => expand_weight hs hh j p.1 p.2)).trans ?_
  rw [Summable.tsum_finsetSum hW]
  apply sum_congr rfl
  intro i _
  unfold W
  rw [tsum_mul_left, ← tsum_mul_tsum_of_summable_norm (hA i).norm (hB i).norm]
  rfl

end MathlibExt.Combinatorics.PrimeWalk
