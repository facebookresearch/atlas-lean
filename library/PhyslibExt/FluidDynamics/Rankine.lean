/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Rankine vortex with a circular core

The normalized stream function is quadratic in the core and logarithmic outside it.

## i. Overview

Use polar coordinates on the whole plane. The velocity is `v(r) eθ`, where `eθ` points
counterclockwise and `v` is signed. There is no radial component or angular dependence,
so the flow is incompressible. Only nonnegative radii have physical meaning.

For `r > 0`, the polar form of the vertical component of Euclidean curl is `(r v)′ / r`.
We prescribe this vorticity off the core boundary. The Cartesian velocity convention
`(−∂y ψ, ∂x ψ)` gives `ψ′ = v` for a radial stream function. We work with these polar
equations, not a differentiable continuation of the velocity across the circle.

## ii. Key results

* `Rankine.Flow` records the velocity, vorticity, and stream function assumptions.
* `Rankine.formula` gives the stream function on both regions, including the center.

## iii. Table of contents

* A. Polar equations and velocity
* B. The normalized stream function

## iv. References

The reference for the combined vortex appears under `Rankine.formula`.
-/

@[expose] public section

open Set Filter Topology ContDiff Real

namespace Rankine

/-! ## A. Polar equations and velocity -/

/-- Polar data of an incompressible, purely azimuthal Rankine vortex in the plane.
Nonzero core vorticity, decay, and separate smoothness describe the physical model.
The integral identities only need the stated continuity and first derivative conditions. -/
structure Flow where
  /-- Radius of the circular core. -/
  a : ℝ
  /-- Signed vorticity in the core. -/
  vort : ℝ
  /-- The core has positive radius. -/
  pos : 0 < a
  /-- The core rotates in one of the two senses. -/
  _signed : vort ≠ 0
  /-- Signed azimuthal velocity as a function of radius. -/
  v : ℝ → ℝ
  /-- Radial stream function. -/
  ψ : ℝ → ℝ
  /-- The velocity vanishes at the center. -/
  regular : v 0 = 0
  /-- The velocity is continuous, including at the core boundary. -/
  continuous : ContinuousOn v (Ici 0)
  /-- The velocity approaches zero at large radius. -/
  _decay : Tendsto v atTop (𝓝 0)
  /-- Smoothness at positive radii inside the circle. -/
  _inside : ContDiffOn ℝ ∞ v (Ioo 0 a)
  /-- Smoothness outside the circle. -/
  _outside : ContDiffOn ℝ ∞ v (Ioi a)
  /-- Polar curl times the radius, with zero exterior vorticity. -/
  curl : ∀ r > 0, r ≠ a → HasDerivAt (fun s => s * v s) (r * if r < a then vort else 0) r
  /-- The Cartesian convention `(−∂y ψ, ∂x ψ)` in radial coordinates. -/
  stream : ∀ r > 0, HasDerivAt ψ (v r) r
  /-- The stream function takes its limiting value at the center. -/
  origin : ContinuousWithinAt ψ (Ici 0) 0
  /-- The additive constant is fixed at the circle. -/
  boundary : ψ a = 0

/-- The signed velocity is linear in the core and inversely proportional to radius outside.
Both descriptions hold at the circle. -/
private lemma velocity (f : Flow) :
    EqOn f.v (fun r => f.vort / 2 * r) (Icc 0 f.a) ∧
    EqOn f.v (fun r => f.vort * f.a ^ 2 / 2 * r⁻¹) (Ici f.a) := by
  have hc : ContinuousOn (fun r => r * f.v r) (Ici 0) := continuousOn_id.mul f.continuous
  have core : EqOn f.v (fun r => f.vort / 2 * r) (Icc 0 f.a) := by
    intro r hr
    rcases hr.1.eq_or_lt with h | h
    · simp only [← h, f.regular, mul_zero]
    have hd (x : ℝ) (hx : x ∈ Ioo 0 r) : HasDerivAt (fun s => s * f.v s) (x * f.vort) x := by
      have hx' := hx.2.trans_le hr.2
      simpa only [ite_eq_left hx'] using f.curl x hx.1 hx'.ne
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h.le
      (hc.mono Icc_subset_Ici_self) hd ((continuous_id.mul continuous_const).intervalIntegrable 0 r)
    rw [intervalIntegral.integral_mul_const, integral_id, zero_mul, sub_zero] at he
    apply mul_left_cancel₀ h.ne'
    rw [← he]
    ring
  refine ⟨core, ?_⟩
  intro r hr
  have hd (x : ℝ) (hx : x ∈ Ioo f.a r) : HasDerivAt (fun s => s * f.v s) 0 x := by
    simpa only [ite_eq_right hx.1.not_gt, mul_zero] using f.curl x (f.pos.trans hx.1) hx.1.ne'
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (show f.a ≤ r from hr)
    (hc.mono (fun _ hx => f.pos.le.trans hx.1)) hd intervalIntegrable_const
  rw [intervalIntegral.integral_zero, eq_comm, sub_eq_zero] at he
  dsimp only
  rw [← div_eq_mul_inv, eq_div_iff (f.pos.trans_le hr).ne', mul_comm, he, core ⟨f.pos.le, le_rfl⟩]
  ring

/-! ## B. The normalized stream function -/

/-- **Rankine vortex with a circular core.** Let a purely azimuthal incompressible flow in
the plane have positive core radius `a`, nonzero signed vorticity `ω` in the core, and zero
vorticity outside. The signed velocity vanishes at the center, is continuous through the
circle, is smooth on either side, and decays at infinity. With velocity `(−∂y ψ, ∂x ψ)`,
the radial stream function continuous at zero and normalized by `ψ(a) = 0` equals
`−ω(a² − r²)/4` for `0 ≤ r ≤ a` and `−ωa² log(a/r)/2` for `r > a`.

The interval identities use `intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le`,
`integral_id`, `integral_inv_of_pos`, and `Real.log_inv`.

Source: [H. Lamb, Hydrodynamics, 6th ed. (1932), Dover printing (1945), Ch. II, Art. 27,
combined vortex, p. 29; Ch. VII, Art. 154, (3)–(7), p. 219; Art. 158, (1)–(2),
p. 231][lamb1932hydrodynamics] (not read; unverified). -/
theorem formula (f : Flow) :
    (∀ r ∈ Icc 0 f.a, f.ψ r = -(1 / 4 : ℝ) * f.vort * (f.a ^ 2 - r ^ 2)) ∧
    (∀ r > f.a, f.ψ r = -(1 / 2 : ℝ) * f.vort * f.a ^ 2 * log (f.a / r)) := by
  have hc : ContinuousOn f.ψ (Ici 0) := by
    intro r hr
    rcases (show 0 ≤ r from hr).eq_or_lt with h | h
    · exact h ▸ f.origin
    · exact (f.stream r h).continuousAt.continuousWithinAt
  have changeStream {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
      (∫ r in x..y, f.v r) = f.ψ y - f.ψ x := by
    have sub : Icc x y ⊆ Ici 0 := (Icc_subset_Ici_iff hxy).mpr hx
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy (hc.mono sub)
      (fun r hr => f.stream r (hx.trans_lt hr.1))
      ((f.continuous.mono sub).intervalIntegrable_of_Icc hxy)
  obtain ⟨core, outer⟩ := velocity f
  constructor
  · intro r hr
    have he := changeStream hr.1 hr.2
    have sub : uIcc r f.a ⊆ Icc 0 f.a := by
      rw [uIcc_of_le hr.2]
      exact Icc_subset_Icc hr.1 le_rfl
    rw [intervalIntegral.integral_congr (core.mono sub), intervalIntegral.integral_const_mul,
      integral_id, f.boundary] at he
    linear_combination he
  · intro r hr
    have he := changeStream f.pos.le hr.le
    have sub : uIcc f.a r ⊆ Ici f.a := by
      rw [uIcc_of_le hr.le]
      exact Icc_subset_Ici_self
    rw [intervalIntegral.integral_congr (outer.mono sub), intervalIntegral.integral_const_mul,
      integral_inv_of_pos f.pos (f.pos.trans hr), f.boundary, sub_zero] at he
    rw [← he, ← inv_div r f.a, log_inv]
    ring

end Rankine
