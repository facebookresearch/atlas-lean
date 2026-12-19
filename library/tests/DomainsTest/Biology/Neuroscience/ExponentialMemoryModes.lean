/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.ExponentialMemoryModes

/-! # Tests for differentiated exponential-memory fields -/

open Domains.Biology.Neuroscience.ExponentialMemoryModes MeasureTheory Set

noncomputable section

private def kernel (y : ℝ) : ℝ := Real.exp (-|y|) / 2

private theorem kernel_even : Function.Even kernel := fun y ↦ by simp [kernel]

private theorem kernel_mass : Integrable kernel ∧ (∫ y, |kernel y|) = 1 := by
  have hp : IntegrableOn kernel (Ioi 0) :=
    IntegrableOn.congr_fun ((integrableOn_exp_neg_Ioi 0).div_const 2)
      (fun y hy ↦ by simp [kernel, abs_of_pos hy]) measurableSet_Ioi
  have hn : IntegrableOn kernel (Iic 0) :=
    IntegrableOn.congr_fun ((integrableOn_exp_Iic 0).div_const 2)
      (fun y hy ↦ by simp [kernel, abs_of_nonpos hy]) measurableSet_Iic
  have hi : Integrable kernel := (integrableOn_univ.mp <| by
    simpa using hn.union hp)
  refine ⟨hi, ?_⟩
  have habs (y : ℝ) : |kernel y| = kernel y := abs_of_nonneg (by unfold kernel; positivity)
  simp only [habs]
  have vp : (∫ y in Ioi 0, kernel y) = 1 / 2 := by
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun y ↦ Real.exp (-y) / 2)
      (fun y hy ↦ by simp [kernel, abs_of_pos hy]), integral_div, integral_exp_neg_Ioi_zero]
  have vn : (∫ y in Iic 0, kernel y) = 1 / 2 := by
    rw [setIntegral_congr_fun measurableSet_Iic (g := fun y ↦ Real.exp y / 2)
      (fun y hy ↦ by simp [kernel, abs_of_nonpos hy]), integral_div, integral_exp_Iic_zero]
  rw [← integral_add_compl (s := Ioi 0) measurableSet_Ioi hi, compl_Ioi, vp, vn]
  norm_num

-- Differentiate a genuinely nonlinear (quadratic) transfer, not an assumed linear response.
-- The perturbation is nonconstant in time and uniformly bounded on the entire observed past.
private theorem quadratic_direction :
    HasDerivAt (fun e : ℝ ↦ field kernel (fun v ↦ v ^ 2) 1 1 1 1 1 2
    (fun p ↦ 1 + e * Real.sin p.2) 0 0)
    (variation kernel 1 1 1 1 2 (fun p ↦ Real.sin p.2) 0 0) 0 := by
  have hd := field_hasDerivAt kernel (fun v ↦ v ^ 2) 1 1 1 1 1 2 0 0 kernel_mass.1
    (by norm_num) (by norm_num) (by fun_prop) (fun p ↦ Real.sin p.2) (by fun_prop)
    ⟨1, fun p _ ↦ by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one p.2⟩
  simpa [deriv_fun_pow] using hd

-- Identity transfer, nonzero normalized connectivity, gain seven tenths; all real frequencies.
private theorem identity_gain (z : ℂ) (hz : 0 ≤ z.re) (k : ℝ) :
    ¬ IsMode kernel 1 1 (7 / 10) 1 (deriv id (0 : ℝ)) z k := by
  apply no_mode_of_gain_le_one kernel_mass.1 kernel_even (by norm_num) (by norm_num)
    (by norm_num) _ _ _ hz
  norm_num [kernel_mass.2, deriv_id'']

-- Boundary gain one, including the imaginary axis.
private theorem unit_gain (b k : ℝ) : ¬ IsMode kernel 1 1 1 1 1 (b * Complex.I) k := by
  apply no_mode_of_gain_le_one kernel_mass.1 kernel_even (by norm_num) (by norm_num)
    (by norm_num) _ _ _ (by simp)
  norm_num [kernel_mass.2]

-- A zero kernel gives zero loop gain, not a strict bound by that zero gain.
private theorem zero_gain (c k : ℝ) (z : ℂ) (hz : 0 ≤ z.re) :
    ¬ IsMode (fun _ ↦ 0) 1 1 c 1 1 z k := by
  apply no_mode_of_gain_le_one (integrable_zero ..) (fun _ ↦ rfl) (by norm_num) (by norm_num)
    (by norm_num) _ _ _ hz
  simp

-- No bound on the slope or coupling is needed at temporal exponent zero.
private theorem arbitrary_static (c d k : ℝ) : ¬ IsMode kernel 1 1 c 1 d 0 k :=
  no_static_mode kernel_mass.1 kernel_even (by norm_num) (by norm_num) (by norm_num) c d k

-- A growing mode really occurs outside the bound: the lag transform is 1/2, and so is the
-- delayed spatial transform. Omitting either attenuation gives the wrong coupling.
private theorem growing_symbol : symbol kernel 1 1 0 = 1 / 2 := by
  have hi (y : ℝ) : (kernel y : ℂ) *
      Complex.exp (-(1 : ℂ) * (|y| / 1 : ℝ) - Complex.I * (0 : ℝ) * y) =
      ((Real.exp (-2 * |y|) / 2 : ℝ) : ℂ) := by
    simp only [kernel, div_one, Complex.ofReal_zero, mul_zero, zero_mul, sub_zero, neg_one_mul,
      Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_exp, Complex.ofReal_mul,
      Complex.ofReal_neg]
    rw [div_mul_eq_mul_div, ← Complex.exp_add]
    congr 2
    ring
  simp only [symbol, hi, integral_complex_ofReal]
  let g := fun y : ℝ ↦ Real.exp (-2 * |y|) / 2
  have hp : IntegrableOn g (Ioi 0) := IntegrableOn.congr_fun
    ((integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0).div_const 2)
    (fun y hy ↦ by simp [g, abs_of_pos hy]) measurableSet_Ioi
  have hn : IntegrableOn g (Iic 0) := IntegrableOn.congr_fun
    ((integrableOn_exp_mul_Iic (a := 2) (by norm_num) 0).div_const 2)
    (fun y hy ↦ by simp [g, abs_of_nonpos hy]) measurableSet_Iic
  have hgi : Integrable g := integrableOn_univ.mp (by simpa using hn.union hp)
  change (↑(∫ y, g y) : ℂ) = 1 / 2
  rw [← integral_add_compl (s := Ioi 0) measurableSet_Ioi hgi, compl_Ioi,
    setIntegral_congr_fun measurableSet_Ioi (g := fun y ↦ Real.exp (-2 * y) / 2)
      (fun y hy ↦ by simp [g, abs_of_pos hy]),
    setIntegral_congr_fun measurableSet_Iic (g := fun y ↦ Real.exp (2 * y) / 2)
      (fun y hy ↦ by simp [g, abs_of_nonpos hy]), integral_div, integral_div,
    integral_exp_mul_Ioi (by norm_num), integral_exp_mul_Iic (by norm_num)]
  norm_num

private theorem growing_mode : IsMode kernel 1 1 8 1 1 1 0 := by
  rw [mode_iff kernel_mass.1 kernel_even (by norm_num) (by norm_num) (by norm_num) _ _ _
    (by norm_num), growing_symbol]
  norm_num

-- In (2.1), J=0, E=0, I₀=1, v=0, α=τ=1 leave unit past input and zero integrated leak.
-- The very same constant history has zero drift in the differentiated field (2.7).
private theorem original_constant_incompatible :
    field (fun _ ↦ 0) id 1 1 1 1 0 1 (fun _ ↦ 0) 0 0 = 0 ∧
    (0 : ℝ) ≠ (∫ u : ℝ in Ioi 0, Real.exp (-u) *
      ((∫ _ : ℝ, (0 : ℝ) * id (0 : ℝ)) + 1)) + (∫ _ : ℝ in Iic 0, (0 : ℝ) - 0 / 1) := by
  constructor
  · apply (constant_field_eq_zero_iff _ _ (by norm_num) (by norm_num) _ _ _ _ _ _ _).2
    norm_num
  · simp [integral_exp_Iic_zero]

-- α=1 and z=−2 give a nonzero denominator, but the real lag integrand is exp(u).
private theorem divergent_history : (1 : ℝ) + (-2) ≠ 0 ∧
    ¬ IntegrableOn (fun u : ℝ ↦ Real.exp (-(1 + -2) * u)) (Ioi 0) := by
  constructor
  · norm_num
  · norm_num
    intro hi
    have hb : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioi 0) := by
      apply hi.mono' aestronglyMeasurable_const
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      simpa using Real.one_le_exp (show 0 ≤ u from le_of_lt hu)
    simp [integrableOn_const_iff] at hb

end
