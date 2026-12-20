/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Fourier coefficients of periodic entire functions of exponential type

Let `f` be entire and `1`-periodic with `‖f z‖ ≤ C exp (c π |Im z|)`. Then the `n`-th Fourier
coefficient `∫₀¹ f x e^{-2π i n x} dx` vanishes whenever `c < 2 |n|`: shifting the line of
integration to `Im z = ± t` multiplies the integral by `e^{∓ 2π n t}` while the growth bound allows
only `e^{c π t}`, and letting `t → ∞` forces the coefficient to be zero.
-/

@[expose] public section

open Complex Set Filter MeasureTheory
open scoped Real Topology

namespace Complex

/-- The `n`-th Fourier coefficient of a `1`-periodic entire function with `c ≥ 0` and
`‖f z‖ ≤ C exp (c π |Im z|)` vanishes when `c < 2 |n|`. The factor for the translated
coefficient is `e^{∓ 2π n t}`, while the shifted kernel grows only like `e^{c π t}`. -/
theorem intervalIntegral_mul_exp_eq_zero_of_periodic_of_norm_le (f : ℂ → ℂ) (c C : ℝ)
    (hf : Differentiable ℂ f)
    (hper : Function.Periodic f 1)
    (hc : 0 ≤ c)
    (hgrowth : ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (c * Real.pi * |z.im|))
    (n : ℤ) (hn : c < 2 * |(n : ℝ)|) :
    (∫ x : ℝ in (0 : ℝ)..1,
      f x * Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * x))) = 0 := by
  let g : ℂ → ℂ := fun z =>
    f z * Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * z))
  have hgdiff : Differentiable ℂ g :=
    hf.mul (Complex.differentiable_exp.comp (by fun_prop))
  have hgper : Function.Periodic g 1 := by
    intro z
    change f (z + 1) * _ = f z * _
    rw [hper z]
    congr 1
    have heq :
        -(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (z + 1)) =
          -(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * z) +
            ((-n : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [heq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I]
    simp
  have hshift (t : ℝ) :
      (∫ x : ℝ in (0 : ℝ)..1, g x) =
        ∫ x : ℝ in (0 : ℝ)..1, g (x + t * Complex.I) := by
    have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
      g (0 : ℂ) ((1 : ℂ) + (t : ℂ) * Complex.I) hgdiff.differentiableOn
    norm_num at hrect
    have hv : (∫ y : ℝ in (0 : ℝ)..t, g ((1 : ℂ) + y * Complex.I)) =
        ∫ y : ℝ in (0 : ℝ)..t, g (y * Complex.I) := by
      apply intervalIntegral.integral_congr
      intro y hy
      simpa [add_assoc, add_comm, add_left_comm] using hgper (y * Complex.I)
    rw [hv] at hrect
    simp only [add_sub_cancel_right] at hrect
    exact sub_eq_zero.mp hrect
  change (∫ x : ℝ in (0 : ℝ)..1, g x) = 0
  have hn0 : n ≠ 0 := by
    intro hnzero
    subst n
    have : c < 0 := by simpa using hn
    exact (not_lt_of_ge hc) this
  have habsnpos : 0 < |(n : ℝ)| := abs_pos.mpr (by exact_mod_cast hn0)
  rcases lt_or_gt_of_ne hn0 with hnneg | hnpos
  · let d : ℝ := -(2 * Real.pi * |(n : ℝ)| - c * Real.pi)
    have hd : d < 0 := by
      dsimp [d]
      have hp : 0 < (2 * |(n : ℝ)| - c) * Real.pi :=
        mul_pos (sub_pos.mpr hn) Real.pi_pos
      nlinarith
    have hbound (T : ℝ) (hT : 0 ≤ T) :
        ‖∫ x : ℝ in (0 : ℝ)..1, g (x + T * Complex.I)‖ ≤
          C * Real.exp (d * T) := by
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun x : ℝ => g (x + T * Complex.I))
        (C := C * Real.exp (d * T)) (a := (0 : ℝ)) (b := 1)
      refine hb ?_ |>.trans_eq ?_
      · intro x hx
        dsimp [g]
        rw [norm_mul, Complex.norm_exp]
        have him : (↑x + ↑T * Complex.I : ℂ).im = T := by norm_num
        calc
          ‖f (↑x + ↑T * Complex.I)‖ * Real.exp (-(2 * (Real.pi : ℂ) * Complex.I *
              (n : ℂ) * ((x : ℂ) + (T : ℂ) * Complex.I))).re
              ≤ (C * Real.exp (c * Real.pi * |(↑x + ↑T * Complex.I : ℂ).im|)) *
                Real.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) *
                  ((x : ℂ) + (T : ℂ) * Complex.I))).re := by
                    gcongr
                    exact hgrowth _
          _ = C * Real.exp (d * T) := by
            rw [him, abs_of_nonneg hT]
            have hnreal : (n : ℝ) = -|(n : ℝ)| := by
              rw [abs_of_neg (by exact_mod_cast hnneg)]
              ring
            rw [show (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) *
              ((x : ℂ) + (T : ℂ) * Complex.I))).re = 2 * Real.pi * (n : ℝ) * T by
                norm_num]
            rw [mul_assoc, ← Real.exp_add]
            congr 1
            dsimp [d]
            rw [hnreal]
            simp only [abs_neg, abs_abs]
            ring_nf
      · norm_num
    have hlim : Tendsto (fun T : ℝ => C * Real.exp (d * T)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg hd)).const_mul C
    have hzero : ‖∫ x : ℝ in (0 : ℝ)..1, g x‖ ≤ 0 := by
      refine le_of_tendsto_of_tendsto
        (tendsto_const_nhds : Tendsto (fun _ : ℝ =>
          ‖∫ x : ℝ in (0 : ℝ)..1, g x‖) atTop _) hlim ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
      rw [hshift T]
      exact hbound T hT
    exact norm_eq_zero.mp (le_antisymm hzero (norm_nonneg _))
  · let d : ℝ := -(2 * Real.pi * |(n : ℝ)| - c * Real.pi)
    have hd : d < 0 := by
      dsimp [d]
      have hp : 0 < (2 * |(n : ℝ)| - c) * Real.pi :=
        mul_pos (sub_pos.mpr hn) Real.pi_pos
      nlinarith
    have hbound (T : ℝ) (hT : 0 ≤ T) :
        ‖∫ x : ℝ in (0 : ℝ)..1, g (x - T * Complex.I)‖ ≤
          C * Real.exp (d * T) := by
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun x : ℝ => g (x - T * Complex.I))
        (C := C * Real.exp (d * T)) (a := (0 : ℝ)) (b := 1)
      refine hb ?_ |>.trans_eq ?_
      · intro x hx
        dsimp [g]
        rw [norm_mul, Complex.norm_exp]
        have him : (↑x - ↑T * Complex.I : ℂ).im = -T := by norm_num
        calc
          ‖f (↑x - ↑T * Complex.I)‖ * Real.exp (-(2 * (Real.pi : ℂ) * Complex.I *
              (n : ℂ) * ((x : ℂ) - (T : ℂ) * Complex.I))).re
              ≤ (C * Real.exp (c * Real.pi * |(↑x - ↑T * Complex.I : ℂ).im|)) *
                Real.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) *
                  ((x : ℂ) - (T : ℂ) * Complex.I))).re := by
                    gcongr
                    exact hgrowth _
          _ = C * Real.exp (d * T) := by
            rw [him, abs_neg, abs_of_nonneg hT]
            have hnreal : (n : ℝ) = |(n : ℝ)| := (abs_of_pos (by exact_mod_cast hnpos)).symm
            rw [show (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) *
              ((x : ℂ) - (T : ℂ) * Complex.I))).re = -(2 * Real.pi * (n : ℝ) * T) by
                norm_num]
            rw [mul_assoc, ← Real.exp_add]
            congr 1
            dsimp [d]
            rw [hnreal]
            simp only [abs_abs]
            ring_nf
      · norm_num
    have hlim : Tendsto (fun T : ℝ => C * Real.exp (d * T)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg hd)).const_mul C
    have hzero : ‖∫ x : ℝ in (0 : ℝ)..1, g x‖ ≤ 0 := by
      refine le_of_tendsto_of_tendsto
        (tendsto_const_nhds : Tendsto (fun _ : ℝ =>
          ‖∫ x : ℝ in (0 : ℝ)..1, g x‖) atTop _) hlim ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
      rw [hshift (-T)]
      simpa only [ofReal_neg, neg_mul, sub_eq_add_neg, add_comm] using hbound T hT
    exact norm_eq_zero.mp (le_antisymm hzero (norm_nonneg _))

end Complex
