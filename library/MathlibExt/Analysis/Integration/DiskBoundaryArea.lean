/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Complex.WindingNumber
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Three area forms on the boundary of a disk

Use the circle path in the complex plane, but integrate real one-forms: the real and imaginary
projections extract the two components of the velocity. The center contributes only first powers
of sine or cosine, whose integrals vanish over a full turn.
-/

public section

open Complex MeasureTheory Set
open scoped Real

namespace DiskBoundaryArea

private theorem angular_integral (c : ℂ) (r : ℝ) (ω : ℂ → ℂ →L[ℝ] ℝ) :
    curveIntegral ω (circlePath c r) =
      ∫ θ in (0 : ℝ)..2 * π, ω (circleMap c r θ) (circleMap 0 r θ * I) := by
  have he : EqOn (circlePath c r).extend (fun t => circleMap c r (2 * π * t)) (Icc 0 1) := by
    intro t ht; rw [Path.extend_apply _ ht]; rfl
  have hd (t : ℝ) (ht : t ∈ Icc 0 1) : derivWithin (circlePath c r).extend unitInterval t =
      (2 * π) • (circleMap 0 r (2 * π * t) * I) := by
    have hs : HasDerivAt (fun s : ℝ => 2 * π * s) (2 * π) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * π)
    exact (((hasDerivAt_circleMap c r _).scomp t hs).hasDerivWithinAt.congr_of_mem he ht
      ).derivWithin (uniqueDiffOn_Icc_zero_one t ht)
  have hscale := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
    (f := fun θ => ω (circleMap c r θ) (circleMap 0 r θ * I)) (2 * π)
  simp only [mul_zero, mul_one] at hscale
  rw [curveIntegral_def, ← hscale, ← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro t ht; rw [uIcc_of_le zero_le_one] at ht
  rw [curveIntegralFun_def, hd t ht, he ht, map_smul]

private theorem trig_term {f : ℝ → ℝ} (hf : Continuous f)
    (h₁ : (∫ t in (0 : ℝ)..2 * π, f t) = 0) (h₂ : (∫ t in (0 : ℝ)..2 * π, f t ^ 2) = π)
    (a b : ℝ) : (∫ t in (0 : ℝ)..2 * π, a * f t + b * f t ^ 2) = b * π := by
  have h₃ : IntervalIntegrable (fun t => a * f t) volume 0 (2 * π) :=
    (show Continuous (fun t => a * f t) from continuous_const.mul hf).intervalIntegrable _ _
  have h₄ : IntervalIntegrable (fun t => b * f t ^ 2) volume 0 (2 * π) :=
    (show Continuous (fun t => b * f t ^ 2) from continuous_const.mul (hf.pow 2))
      |>.intervalIntegrable _ _
  rw [intervalIntegral.integral_add h₃ h₄, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, h₁, h₂]
  ring

private theorem area_combination (c : ℂ) (r a b : ℝ) :
    (∫ᶜ z in circlePath c r, ((-(a * z.im)) • reCLM + (b * z.re) • imCLM)) =
      (a + b) * π * r ^ 2 := by
  let S := fun t : ℝ => (a * c.im * r) * Real.sin t + (a * r ^ 2) * Real.sin t ^ 2
  let C := fun t : ℝ => (b * c.re * r) * Real.cos t + (b * r ^ 2) * Real.cos t ^ 2
  have hS : Continuous S := by unfold S; fun_prop
  have hC : Continuous C := by unfold C; fun_prop
  rw [angular_integral]
  calc
    _ = ∫ t in (0 : ℝ)..2 * π, S t + C t := by
      apply intervalIntegral.integral_congr
      intro t _
      simp [S, C, circleMap, Complex.exp_re, Complex.exp_im, Complex.mul_re, Complex.mul_im]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add (hS.intervalIntegrable _ _) (hC.intervalIntegrable _ _)]
      have hs := trig_term Real.continuous_sin (by simp [integral_sin])
        (by simp [integral_sin_sq]) (a * c.im * r) (a * r ^ 2)
      have hc := trig_term Real.continuous_cos (by simp [integral_cos])
        (by simp [integral_cos_sq]) (b * c.re * r) (b * r ^ 2)
      rw [show (∫ t in (0 : ℝ)..2 * π, S t) = _ from hs,
        show (∫ t in (0 : ℝ)..2 * π, C t) = _ from hc]
      ring

/-- **The boundary integral of minus the ordinate against the horizontal displacement.**
For the planar path $z(t)=c+r e^{2\pi i t}$, $0\le t\le1$, with $z=x+iy$, the line integral
of $-y\,dx$ equals $\pi r^2$. For positive $r$ this path traverses the disk boundary once
counterclockwise.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§10.6, Exercise 10.6.4(a), p. 133. The value $\pi r^2$, and the same parametrized formula for zero
and negative $r$, are derived here. -/
theorem integral_neg_y_dx (c : ℂ) (r : ℝ) :
    (∫ᶜ z in circlePath c r, (-z.im) • reCLM) = π * r ^ 2 := by
  simpa using area_combination c r 1 0

/-- **The boundary integral of the abscissa against the vertical displacement.**
For the planar path $z(t)=c+r e^{2\pi i t}$, $0\le t\le1$, with $z=x+iy$, the line integral
of $x\,dy$ equals $\pi r^2$. For positive $r$ this is the positively oriented boundary integral.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§10.6, Exercise 10.6.4(b), p. 133. The value $\pi r^2$, also for zero and negative radius
parameters, is derived here. -/
theorem integral_x_dy (c : ℂ) (r : ℝ) :
    (∫ᶜ z in circlePath c r, z.re • imCLM) = π * r ^ 2 := by
  simpa using area_combination c r 0 1

/-- **The symmetric area form on a disk boundary.**
The integral of $-(y/2)\,dx+(x/2)\,dy$ on $z(t)=c+r e^{2\pi i t}$, $0\le t\le1$, is $\pi r^2$.
Here $x,y$ are the real and imaginary coordinates, and positive $r$ gives the counterclockwise
circle of radius $r$ centered at $c$.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§10.6, Exercise 10.6.4(c), p. 133. The value $\pi r^2$, including nonpositive $r$, is derived here.
-/
theorem integral_symmetric_area_form (c : ℂ) (r : ℝ) :
    (∫ᶜ z in circlePath c r, ((-(z.im / 2)) • reCLM + (z.re / 2) • imCLM)) = π * r ^ 2 := by
  have hhalf (s : ℝ) : (1 / 2 : ℝ) * s = s / 2 := by ring
  simpa only [hhalf, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_mul] using
    area_combination c r (1 / 2) (1 / 2)

end DiskBoundaryArea
