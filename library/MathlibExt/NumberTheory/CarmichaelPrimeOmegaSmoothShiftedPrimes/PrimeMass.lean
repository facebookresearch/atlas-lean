/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.CarmichaelPrimeOmegaSmoothShiftedPrimes.Discrepancy
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import MathlibExt.NumberTheory.PrimeCounting.ExplicitPrimeEstimates
import MathlibExt.NumberTheory.PrimeCounting.PrimeLogPartialSummation
import Mathlib.Tactic

/-!
# Averaging over primes between two powers

Partial summation gives a positive main term over this range. Choosing both powers
just below one half makes each error term smaller than the main term.
-/

open Finset Real Filter Chebyshev MeasureTheory
open scoped ArithmeticFunction.vonMangoldt

namespace MetaMathlibExt.SmoothShiftedPrimes

noncomputable section

private lemma integrable_theta {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t ↦ theta t / t ^ 2) volume a b := by
  simp only [div_eq_mul_inv]
  refine theta_mono.intervalIntegrable.mul_continuousOn ?_
  rw [Set.uIcc_of_le hab]
  exact (continuousOn_id.pow 2).inv₀ fun _ ht ↦ pow_ne_zero _ (ha.trans_le ht.1).ne'

private lemma log_mass {P Q : ℝ} (hP : 65536 ≤ P) (hPQ : P ≤ Q) :
    0.91 * (log Q - log P) - 1.11 ≤
      ∑ p ∈ Nat.primesLE ⌊Q⌋₊ \ Nat.primesLE ⌊P⌋₊, log p / p := by
  have hp1 : 1 ≤ P := by linarith
  have hp := zero_lt_one.trans_le hp1
  have hq := hp.trans_le hPQ
  have hθ := integrable_theta hp hPQ
  have hi : IntervalIntegrable (fun t : ℝ ↦ 0.91 * t⁻¹) volume P Q := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hPQ]
    exact continuousOn_const.mul (continuousOn_id.inv₀ fun _ ht ↦ (hp.trans_le ht.1).ne')
  have he : (∫ t in P..Q, (0.91 : ℝ) * t⁻¹) ≤ ∫ t in P..Q, theta t / t ^ 2 := by
    apply intervalIntegral.integral_mono_on hPQ hi hθ
    intro t ht
    have ht' := hp.trans_le ht.1
    have htθ := (ExplicitPrimeEstimates.theta_bounds_of_65536_le t (hP.trans ht.1)).2
    field_simp
    linarith
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hp hq, log_div hq.ne' hp.ne'] at he
  have hb : theta P / P ≤ 1.11 :=
    (div_le_iff₀ hp).mpr (ExplicitPrimeEstimates.theta_bounds_of_65536_le P hP).1
  rw [eq_sub_of_add_eq (sum_sdiff (Nat.primesLE_mono (Nat.floor_mono hPQ))
    (f := fun p : ℕ ↦ log p / p)),
    sum_log_div_prime_eq_theta_div_add_integral, sum_log_div_prime_eq_theta_div_add_integral,
    ← intervalIntegral.integral_of_le (hp1.trans hPQ), ← intervalIntegral.integral_of_le hp1,
    ← intervalIntegral.integral_add_adjacent_intervals (integrable_theta zero_lt_one hp1) hθ]
  linarith [div_nonneg (theta_nonneg Q) hq.le]

private lemma power_log {s : ℝ} (hs : s < 1) (n : ℕ) :
    ∀ᶠ X : ℝ in atTop, X ^ s * log X ^ n ≤ X := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    (isLittleO_log_rpow_rpow_atTop (n : ℝ) (sub_pos.mpr hs)).bound zero_lt_one] with X hx h
  have hx' := zero_lt_one.trans hx
  simp only [Real.norm_eq_abs, Real.rpow_natCast, one_mul, abs_of_pos (rpow_pos_of_pos hx' _)] at h
  have h' := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) (rpow_pos_of_pos hx' s).le
  rwa [← rpow_add hx', add_sub_cancel, rpow_one] at h'

/-- For `1/4 < a < b`, `7/16 < b < 1/2` and `1/2 + 2b - a < 1`, every sufficiently
large real `X` admits a finite set `S` of primes in `(X^a,X^b]` with sum of `log p / p`
at least `(b-a) log X / 2`. For each `1 ≤ T ≤ X` the sum of `Λ(n) errorWeight(S,n) weight(T,n)`
on `1 ≤ n ≤ X` has absolute value at most `14 X`. -/
public lemma eventually_moduli {a b : ℝ} (ha : 1 / 4 < a) (hab : a < b)
    (hb : 7 / 16 < b) (hb' : b < 1 / 2) (hs : 1 / 2 + 2 * b - a < 1) :
    ∀ᶠ X : ℝ in atTop, ∃ S : Finset ℕ,
      (∀ p ∈ S, Nat.Prime p ∧ X ^ a < p ∧ (p : ℝ) ≤ X ^ b) ∧
      (b - a) / 2 * log X ≤ (∑ p ∈ S, log p / p) ∧
      ∀ T : ℝ, 1 ≤ T → T ≤ X →
        |∑ n ∈ Ioc 0 ⌊X⌋₊, Λ n * (errorWeight S n * weight T n)| ≤ 14 * X := by
  have ha' : 0 < a := by linarith only [ha]
  have hba := sub_pos.mpr hab
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    (tendsto_rpow_atTop ha').eventually (eventually_ge_atTop 65536),
    tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    tendsto_log_atTop.eventually (eventually_ge_atTop (3 / (b - a))),
    power_log (s := b + 1 / 8 * 2) (by linarith) 4,
    power_log (s := b * 2 - a + 1 / 2) (by linarith) 3,
    power_log (s := b + 1 - a * 2) (by linarith) 3] with X hx hP hl hdiff h1 h2 h3
  have hx' := zero_lt_one.trans hx
  have hp := rpow_pos_of_pos hx' a
  have hq := one_le_rpow hx.le (ha'.trans hab).le
  have hpq := rpow_le_rpow_of_exponent_le hx.le hab.le
  let S := Nat.primesLE ⌊X ^ b⌋₊ \ Nat.primesLE ⌊X ^ a⌋₊
  have hS : ∀ p ∈ S, Nat.Prime p ∧ X ^ a < p ∧ (p : ℝ) ≤ X ^ b := by
    intro p hm
    rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE, Nat.le_floor_iff (hp.le.trans hpq),
      Nat.le_floor_iff hp.le] at hm
    exact ⟨hm.1.2, lt_of_not_ge (fun h ↦ hm.2 ⟨h, hm.1.2⟩), hm.1.1⟩
  refine ⟨S, hS, ?_, ?_⟩
  · refine le_trans ?_ (log_mass hP hpq)
    rw [log_rpow hx', log_rpow hx']
    linarith [(div_le_iff₀ hba).mp hdiff]
  intro T ht htx
  have he (u : ℝ) : X ^ (u * 2) = (X ^ u) ^ 2 := by
    simpa using rpow_mul_natCast hx'.le u 2
  have hqx : X ^ b ≤ X := by
    simpa using rpow_le_rpow_of_exponent_le hx.le (show b ≤ 1 by linarith only [hb'])
  have hup : (X ^ (1 / 8 : ℝ)) ^ 2 < X ^ a := by
    rw [← he]; exact rpow_lt_rpow_of_exponent_lt hx (by linarith)
  have hu : X ≤ (X ^ b) ^ 2 * X ^ (1 / 8 : ℝ) := by
    rw [← he, ← rpow_add hx']
    simpa using rpow_le_rpow_of_exponent_le hx.le (show 1 ≤ b * 2 + 1 / 8 by linarith)
  refine (discrepancy_le (fun p hm ↦ ⟨(hS p hm).1, (hS p hm).2.1.le, (hS p hm).2.2⟩)
    hp hq hqx (one_le_rpow hx.le (by norm_num)) hup hu hl ht htx).trans ?_
  rw [rpow_add hx', he] at h1
  rw [rpow_add hx', rpow_sub hx', he, ← sqrt_eq_rpow] at h2
  rw [rpow_sub hx', rpow_add hx', rpow_one, he] at h3
  linear_combination 9 * h1 + 4 * h2 + h3

end

end MetaMathlibExt.SmoothShiftedPrimes
