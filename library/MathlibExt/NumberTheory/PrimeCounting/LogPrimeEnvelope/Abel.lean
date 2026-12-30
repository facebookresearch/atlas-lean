/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeCounting.LogPrimeEnvelope.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integrating the lower estimate for theta

Keep the part of the Abel integral from 10^16 onwards and minorize its
integrand by the derivative of an elementary function.
-/

namespace MetaMathlibExt.LogPrimeEnvelope

open Real Chebyshev MeasureTheory intervalIntegral

private noncomputable def primitive (x : ℝ) := x / log x ^ 2 + 2 * x / log x ^ 3

private noncomputable def slope (x : ℝ) := 1 / log x ^ 2 - 6 / log x ^ 4

private theorem derivative {x : ℝ} (hx : 1 < x) : HasDerivAt primitive (slope x) x := by
  have hx₀ : 0 < x := by linarith
  have hl := log_pos hx
  have h := hasDerivAt_log hx₀.ne'
  have hi := hasDerivAt_id' x
  have h₁ := hi.fun_div (h.pow 2) (pow_ne_zero 2 hl.ne')
  have h₂ := (hi.const_mul 2).fun_div (h.pow 3) (pow_ne_zero 3 hl.ne')
  convert! h₁.fun_add h₂ using 1
  unfold slope
  norm_num
  field_simp
  ring

private theorem slope_le {x : ℝ} (hx : 10 ^ 16 ≤ x) (hx' : log x ≤ 46) :
    0.9925 * slope x ≤ θ x / (x * log x ^ 2) := by
  have hx₀ : 0 < x := by linarith
  have hl := log_pos (show 1 < x by linarith)
  calc
    0.9925 * slope x ≤ 0.9925 * (1 / log x ^ 2) :=
      mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by norm_num)
    _ = 0.9925 * x / (x * log x ^ 2) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (theta_lower hx hx') (by positivity)

private theorem initial_value : primitive (10 ^ 16) ≤ 10 ^ 13 := by
  have h : 36 ≤ log (10 ^ 16) := by
    rw [log_pow, log_ten_eq]
    norm_num
    linarith [log_two_gt_d9, log_five_gt_d9]
  calc
    primitive (10 ^ 16) ≤ (10 : ℝ) ^ 16 / 36 ^ 2 + 2 * 10 ^ 16 / 36 ^ 3 := by
      unfold primitive
      gcongr
    _ ≤ _ := by norm_num

private theorem integral_lower {x : ℝ} (hx : 10 ^ 16 ≤ x) (hx' : log x ≤ 46) :
    0.9925 * (primitive x - 10 ^ 13) ≤ ∫ t in (10 : ℝ) ^ 16..x, θ t / (t * log t ^ 2) := by
  have hi : IntervalIntegrable slope volume (10 ^ 16) x := by
    apply ContinuousOn.intervalIntegrable_of_Icc hx
    have hp (t : ℝ) (ht : t ∈ Set.Icc ((10 : ℝ) ^ 16) x) : 1 < t := by
      linarith [ht.1]
    have hl : ContinuousOn log (Set.Icc ((10 : ℝ) ^ 16) x) :=
      continuousOn_id.log (fun t ht => ne_of_gt (lt_trans zero_lt_one (hp t ht)))
    exact (continuousOn_const.div (hl.pow 2) fun t ht =>
      pow_ne_zero _ (log_pos (hp t ht)).ne').sub (continuousOn_const.div (hl.pow 4)
        fun t ht => pow_ne_zero _ (log_pos (hp t ht)).ne')
  have hθ : IntervalIntegrable (fun t => θ t / (t * log t ^ 2)) volume (10 ^ 16) x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr
      ((integrableOn_theta_div_id_mul_log_sq x).mono_set (Set.Icc_subset_Icc_left (by norm_num)))
  have he : (∫ t in (10 : ℝ) ^ 16..x, slope t) = primitive x - primitive (10 ^ 16) := by
    apply integral_eq_sub_of_hasDerivAt _ hi
    rw [Set.uIcc_of_le hx]
    exact fun t ht => derivative (by linarith [ht.1])
  calc
    _ ≤ 0.9925 * (primitive x - primitive (10 ^ 16)) := by gcongr; exact initial_value
    _ = ∫ t in (10 : ℝ) ^ 16..x, 0.9925 * slope t := by rw [intervalIntegral.integral_const_mul, he]
    _ ≤ _ := integral_mono_on hx (hi.const_mul _) hθ fun t ht =>
      slope_le ht.1 ((log_le_log (by linarith [ht.1]) ht.2).trans hx')

/-- For `x ≥ 10^16` with `log x ≤ 46`, the Abel integral adds two inverse
powers of `log x` to the estimate for the normalized prime count, with
a correction for the omitted lower end of the interval. -/
public theorem count_lower {x : ℝ} (hx : 10 ^ 16 ≤ x) (hx' : log x ≤ 46) :
    0.9925 * (1 + 1 / log x + 2 / log x ^ 2 - log x * 10 ^ 13 / x) ≤
      (Nat.primeCounting ⌊x⌋₊ : ℝ) * log x / x := by
  have hx₀ : 0 < x := by linarith
  have hx₂ : 2 ≤ x := by linarith
  have hl := log_pos (show 1 < x by linarith)
  have hi : IntervalIntegrable (fun t => θ t / (t * log t ^ 2)) volume 2 x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx₂).mpr
      (integrableOn_theta_div_id_mul_log_sq x)
  have he : 0.9925 * (primitive x - 10 ^ 13) ≤ ∫ t in (2 : ℝ)..x, θ t / (t * log t ^ 2) := by
    apply (integral_lower hx hx').trans
    apply integral_mono_interval (by norm_num) hx le_rfl _ hi
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact div_nonneg (theta_nonneg t) (mul_nonneg (by linarith [ht.1]) (sq_nonneg _))
  rw [primeCounting_eq_theta_div_log_add_integral hx₂]
  calc
    _ = (0.9925 * x / log x + 0.9925 * (primitive x - 10 ^ 13)) * log x / x := by
      unfold primitive
      field_simp
      ring
    _ ≤ _ := by gcongr; exact theta_lower hx hx'

end MetaMathlibExt.LogPrimeEnvelope
