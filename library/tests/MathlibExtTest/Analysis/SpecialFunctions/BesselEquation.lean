/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.BesselEquation
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Tests for Bessel's differential equation

* The zero function solves Bessel's equation of every order.
* A nonzero constant solves Bessel's equation of no order.
* `x ↦ sin x / √x` solves Bessel's equation of order `1 / 2`.
-/

open Set Filter Topology MathlibExt.Analysis.SpecialFunctions

namespace MathlibExtTest.Analysis.SpecialFunctions.BesselEquation

example (p : ℝ) : SolvesBesselEquation p (fun _ => 0) := by
  refine ⟨differentiableOn_const _, ?_, fun x _ => by simp⟩
  simp

example (p c : ℝ) (hc : c ≠ 0) : ¬ SolvesBesselEquation p (fun _ => c) := by
  rintro ⟨-, -, h⟩
  have hx : (0 : ℝ) < |p| + 1 := by positivity
  have := h (|p| + 1) hx
  simp only [deriv_const', mul_zero, zero_add] at this
  have hp : p ^ 2 < (|p| + 1) ^ 2 := by
    rw [← sq_abs p]
    nlinarith [abs_nonneg p]
  have : (|p| + 1) ^ 2 - p ^ 2 = 0 := by
    rcases mul_eq_zero.mp this with h' | h'
    · exact h'
    · exact absurd h' hc
  linarith

-- The first derivative of `x ↦ sin x / √x` at a positive `x`.
theorem hasDerivAt_sin_div_sqrt {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => Real.sin t / Real.sqrt t)
      (Real.cos x / Real.sqrt x - Real.sin x / (2 * x * Real.sqrt x)) x := by
  have hs : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  convert (Real.hasDerivAt_sin x).div (Real.hasDerivAt_sqrt hx.ne') hs using 1
  field_simp
  rw [Real.sq_sqrt hx.le]
  ring

-- The second derivative of `x ↦ sin x / √x` at a positive `x`.
theorem hasDerivAt_deriv_sin_div_sqrt {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => Real.cos t / Real.sqrt t - Real.sin t / (2 * t * Real.sqrt t))
      (-Real.sin x / Real.sqrt x - Real.cos x / (x * Real.sqrt x) +
        3 * Real.sin x / (4 * x ^ 2 * Real.sqrt x)) x := by
  have hs : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have hsq := Real.hasDerivAt_sqrt hx.ne'
  have h2 : HasDerivAt (fun t => 2 * t * Real.sqrt t)
      (2 * Real.sqrt x + 2 * x * (1 / (2 * Real.sqrt x))) x := by
    convert ((hasDerivAt_id' x).const_mul (2 : ℝ)).mul hsq using 1
    ring
  have hden : 2 * x * Real.sqrt x ≠ 0 := by positivity
  convert ((Real.hasDerivAt_cos x).div hsq hs).sub ((Real.hasDerivAt_sin x).div h2 hden)
    using 1
  field_simp
  rw [Real.sq_sqrt hx.le]
  ring

example : SolvesBesselEquation (1 / 2) (fun t => Real.sin t / Real.sqrt t) := by
  have hderiv : EqOn (deriv fun t => Real.sin t / Real.sqrt t)
      (fun t => Real.cos t / Real.sqrt t - Real.sin t / (2 * t * Real.sqrt t)) (Ioi 0) :=
    fun t ht => (hasDerivAt_sin_div_sqrt ht).deriv
  refine ⟨fun t ht => (hasDerivAt_sin_div_sqrt ht).differentiableAt.differentiableWithinAt,
    ?_, fun x hx => ?_⟩
  · refine DifferentiableOn.congr (fun t ht => ?_) hderiv
    exact (hasDerivAt_deriv_sin_div_sqrt ht).differentiableAt.differentiableWithinAt
  · have hev : (deriv fun t => Real.sin t / Real.sqrt t) =ᶠ[𝓝 x]
        fun t => Real.cos t / Real.sqrt t - Real.sin t / (2 * t * Real.sqrt t) :=
      eventually_of_mem (isOpen_Ioi.mem_nhds hx) hderiv
    rw [hev.deriv_eq, (hasDerivAt_deriv_sin_div_sqrt hx).deriv, hderiv hx]
    have hs : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
    field_simp
    ring

end MathlibExtTest.Analysis.SpecialFunctions.BesselEquation
