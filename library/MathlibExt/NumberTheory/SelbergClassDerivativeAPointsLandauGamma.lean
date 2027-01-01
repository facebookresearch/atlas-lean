/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-!
# Gamma ratios on a horizontal line

The two arguments in each ratio from the Selberg functional equation have equal imaginary
parts. Shift the denominator just past the numerator and use a beta integral for the remaining
fractional shift. This avoids a vertical-strip estimate with constants depending on the strip.
-/

open Complex MeasureTheory

namespace MetaMathlibExt

private lemma norm_betaIntegral_le_one {w : ℂ} {b : ℝ} (hw : 1 ≤ w.re) (hb : 1 ≤ b) :
    ‖betaIntegral w b‖ ≤ 1 := by
  rw [betaIntegral, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine (norm_setIntegral_le_of_norm_le_const (C := 1) measure_Ioo_lt_top ?_).trans (by simp)
  intro x hx
  obtain ⟨hx₀, hx₁⟩ := hx
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx₀, ← ofReal_one, ← ofReal_sub,
    norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr hx₁)]
  simp only [sub_re, ofReal_re]
  refine (mul_le_of_le_one_right (by positivity) ?_).trans
    (Real.rpow_le_one hx₀.le hx₁.le (sub_nonneg.mpr hw))
  exact Real.rpow_le_one (by linarith) (by linarith) (by linarith)

private lemma norm_Gamma_shift_le (z : ℂ) (hz : ∀ m : ℕ, z ≠ -m) (n : ℕ) :
    ‖Gamma (z + n) / Gamma z‖ ≤ (‖z‖ + n) ^ n := by
  induction n with
  | zero => simp [Gamma_ne_zero hz]
  | succ n ih =>
    have h : z + n ≠ 0 := mt eq_neg_of_add_eq_zero_left (hz n)
    rw [Nat.cast_succ, ← add_assoc, Gamma_add_one _ h, mul_div_assoc, norm_mul, pow_succ']
    apply mul_le_mul _ (ih.trans (by gcongr; simp)) (norm_nonneg _) (by positivity)
    exact (norm_add_le _ _).trans (by simp)

/-- There is an absolute constant `C ≥ 1` such that for `w` to the right of `z` on the
same horizontal line, with `1 ≤ w.re`, the norm of `Γ(w)/Γ(z)` is at most
`C (‖z‖ + d + 2)^(d + 2)` where `d = w.re - z.re`. -/
public theorem exists_norm_Gamma_ratio_le_rpow :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ z w : ℂ, w.im = z.im → 1 ≤ w.re → z.re ≤ w.re →
      ‖Gamma w / Gamma z‖ ≤ C * (‖z‖ + (w.re - z.re + 2)) ^ (w.re - z.re + 2) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    (differentiable_one_div_Gamma.continuous.comp continuous_ofReal).continuousOn
  refine ⟨max 1 C, le_max_left _ _, fun z w him hw hzw ↦ ?_⟩
  let d := w.re - z.re
  have hd : 0 ≤ d := sub_nonneg.mpr hzw
  let n := ⌈d⌉₊ + 1
  have hn₁ : d + 1 ≤ n := by simp [n, Nat.le_ceil]
  have hn₂ : (n : ℝ) ≤ d + 2 := by
    simp only [n, Nat.cast_add, Nat.cast_one]
    linarith [Nat.ceil_lt_add_one hd]
  let b : ℝ := n - d
  have hb : b ∈ Set.Icc (1 : ℝ) 2 := ⟨by dsimp [b]; linarith, by dsimp [b]; linarith⟩
  have he : w + b = z + n := by
    apply Complex.ext
    · simp only [add_re, ofReal_re, natCast_re, b, d]
      ring
    · simp [him]
  have hb' : 0 < (b : ℂ).re := by simpa using zero_lt_one.trans_le hb.1
  have heq : Gamma w / Gamma z =
      (Gamma (b : ℂ))⁻¹ * betaIntegral w b * (Gamma (z + n) / Gamma z) := by
    rw [← he, ← mul_div_assoc, mul_assoc, mul_comm (betaIntegral _ _),
      ← Gamma_mul_Gamma_eq_betaIntegral (zero_lt_one.trans_le hw) hb']
    field_simp [Gamma_ne_zero_of_re_pos hb']
  have hpos : 1 ≤ ‖z‖ + (d + 2) := by linarith [norm_nonneg z]
  by_cases hz : ∀ m : ℕ, z ≠ -m
  · rw [heq, norm_mul, norm_mul]
    apply mul_le_mul _ _ (norm_nonneg _) (le_max_of_le_left zero_le_one)
    · exact (mul_le_of_le_one_right (norm_nonneg _) (norm_betaIntegral_le_one hw hb.1)).trans
        ((hC b hb).trans (le_max_right _ _))
    · refine (norm_Gamma_shift_le z hz n).trans ?_
      rw [← Real.rpow_natCast]
      exact (Real.rpow_le_rpow (by positivity) (add_le_add_right hn₂ _) (by positivity)).trans
        (Real.rpow_le_rpow_of_exponent_le hpos hn₂)
  · push Not at hz
    obtain ⟨m, hm⟩ := hz
    rw [show Gamma z = 0 from Gamma_eq_zero_iff z |>.mpr ⟨m, hm⟩, div_zero, norm_zero]
    exact mul_nonneg (le_max_of_le_left zero_le_one) (Real.rpow_nonneg (zero_le_one.trans hpos) _)

end MetaMathlibExt
