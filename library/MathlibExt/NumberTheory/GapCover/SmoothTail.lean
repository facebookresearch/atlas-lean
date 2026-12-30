/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GapCover.PrimeMoments
public import MathlibExt.NumberTheory.RankinSmoothBound
import MathlibExt.NumberTheory.PrimeCounting.PrimeReciprocalBounds
import Mathlib.Tactic

/-!
# Smooth numbers left by the zero residue classes

In the Euler product from `rankin_smooth_bound`, compare the tilted reciprocal
prime sum with the ordinary sum and its logarithmic moment.
-/

open Finset Real

namespace MathlibExt.NumberTheory.GapCover

private lemma tilt {s : ℝ} {p z : ℕ} (hp : p ∈ z.primesLE) (hs : 0 ≤ s) :
    (p : ℝ) ^ (s - 1) ≤ 1 / (p : ℝ) + exp (s * log z) * s * (log p / p) := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos
  have hl : log p ≤ log z := log_le_log hp' (by exact_mod_cast (Nat.mem_primesLE.mp hp).1)
  have h : exp (log p * s) - 1 ≤ exp (s * log z) * (log p * s) := by
    have h₁ := mul_le_mul_of_nonneg_left (add_one_le_exp (-(log p * s))) (exp_pos (log p * s)).le
    rw [← exp_add, add_neg_cancel, exp_zero] at h₁
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
      (show log p * s ≤ s * log z by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hl hs))
      (mul_nonneg (log_natCast_nonneg _) hs))
    linarith
  rw [rpow_sub_one hp'.ne', rpow_def_of_pos hp']
  field_simp
  linarith

private lemma local_product {s : ℝ} {p : ℕ} (hp : p.Prime) (hs : s ≤ 1 / 2) :
    0 < 1 - (p : ℝ) ^ (s - 1) ∧
    log ((1 - (p : ℝ) ^ (s - 1))⁻¹) ≤ 4 * (p : ℝ) ^ (s - 1) := by
  have hp' : 2 ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have h : (p : ℝ) ^ (s - 1) ≤ 3 / 4 := by
    refine (rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ (p : ℝ))
      (show s - 1 ≤ -(1 / 2) by linarith)).trans ?_
    rw [rpow_neg (by positivity), ← sqrt_eq_rpow, ← one_div,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_sqrt (Nat.cast_nonneg (α := ℝ) p), sqrt_nonneg (p : ℝ)]
  have ht : 0 < 1 - (p : ℝ) ^ (s - 1) := by linarith
  refine ⟨ht, ?_⟩
  rw [log_inv]
  refine (neg_le_neg (one_sub_inv_le_log_of_pos ht)).trans ?_
  rw [neg_sub, sub_le_iff_le_add, ← one_div, div_le_iff₀ ht]
  nlinarith [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (p : ℝ) ^ (s - 1))]

private lemma tilt_sum {z : ℕ} {s T : ℝ} (hs : 0 ≤ s) (hT : 1 < T)
    (hp : primeExp z ≤ T ^ 2) (hz : 2 * (s * log z) ≤ log (log T)) :
    (∑ p ∈ z.primesLE, (p : ℝ) ^ (s - 1)) ≤ 10 * log T := by
  have hT' : 0 < log T := log_pos hT
  have hx : (∑ p ∈ z.primesLE, 1 / (p : ℝ)) ≤ 2 * log T := by
    have h := log_le_log (exp_pos _) hp
    rw [log_exp, log_pow] at h
    simpa using h
  have hl : exp (s * log z) * (s * log z) ≤ log T := by
    refine (mul_le_mul_of_nonneg_left (show s * log z ≤ exp (s * log z) by
      linarith [add_one_le_exp (s * log z)]) (exp_pos _).le).trans ?_
    rw [← exp_add, ← two_mul]
    exact (le_log_iff_exp_le hT').mp hz
  refine (sum_le_sum (fun p hp => tilt hp hs)).trans ?_
  rw [sum_add_distrib, ← mul_sum]
  linarith [mul_le_mul_of_nonneg_left (Nat.sum_primesLE_log_div_le z)
    (by positivity : 0 ≤ exp (s * log z) * s)]

/-- For positive `y,z` and `T > 1`, let `0 ≤ s ≤ 1/2`. If the exponential
of the reciprocal prime sum through `z` is at most `T²`, `2 s log z ≤ log log T`
and `s log y ≥ 50 log T`, at most `y/T¹⁰` positive integers up to `y`
have every prime divisor at most `z`. -/
public theorem smooth_tail {y z : ℕ} {s T : ℝ} (hy : 0 < y) (hz : 0 < z)
    (hs : 0 ≤ s) (hs' : s ≤ 1 / 2) (hT : 1 < T) (hp : primeExp z ≤ T ^ 2)
    (hz' : 2 * (s * log z) ≤ log (log T)) (hy' : 50 * log T ≤ s * log y) :
    ((Nat.smoothNumbersUpTo y (z + 1)).card : ℝ) ≤ y / T ^ 10 := by
  have h := rankin_smooth_bound y z (1 - s) (by exact_mod_cast hy) (by exact_mod_cast hz)
    (by linarith)
  simp only [MetaMathlibExt.smoothNumberCountingPsi, Nat.floor_natCast, neg_sub] at h
  refine h.trans ?_
  have hl : 0 < (y : ℝ) := by exact_mod_cast hy
  have hT' : 0 < T := by linarith
  have hloc (p : ℕ) (hp : p ∈ z.primesLE) := local_product (Nat.mem_primesLE.mp hp).2 hs'
  have hprod : 0 < ∏ p ∈ z.primesLE, (1 - (p : ℝ) ^ (s - 1))⁻¹ :=
    prod_pos fun p hp => inv_pos.mpr (hloc p hp).1
  rw [← log_le_log_iff (by positivity) (by positivity), log_div hl.ne' (by positivity),
    log_mul (by positivity) hprod.ne', log_rpow hl, log_pow,
    log_prod (fun p hp => (inv_pos.mpr (hloc p hp).1).ne')]
  have hu := sum_le_sum (s := z.primesLE) fun p hp => (hloc p hp).2
  rw [← mul_sum] at hu
  push_cast
  linarith [tilt_sum hs hT hp hz']

end MathlibExt.NumberTheory.GapCover
