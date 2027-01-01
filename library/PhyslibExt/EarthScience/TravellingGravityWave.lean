/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import PhyslibExt.EarthScience.SurfaceGravityWaves

/-!
# Travelling gravity waves in finite depth

A sinusoidal surface elevation fixes both the nonnegative frequency and the potential amplitude.

## i. Overview

The potential uses a hyperbolic cosine centred on the bed. Its normalised depth factor equals
one at the undisturbed surface and has slope `k tanh(kH)` there. At time zero the two surface
conditions, evaluated a quarter wavelength apart, recover the amplitude equations of
`PhyslibExt.EarthScience.SurfaceGravityWaves`. In the reverse direction we differentiate the
mode throughout the strip and verify the boundary conditions for every position and time.

## ii. Key results

* `EarthScience.travelling_gravity_wave` characterises the classical solutions of this form.

## iii. Table of contents

* A. The travelling mode and its dispersion relation

## iv. References

* D. Tong, *Fluid Mechanics*, Cambridge lecture notes, 10 June 2026,
  §4.1.2 (not read; unverified).
* [H. Lamb, *Hydrodynamics* (6th ed., 1932, Dover printing 1945,
  Arts. 228–229)][lamb1932hydrodynamics] (not read; unverified).
-/

public section

open Real Set

namespace EarthScience

/-! ## A. The travelling mode and its dispersion relation -/

/-- **Travelling gravity waves in finite depth.** Let the depth `H`, gravity `g` and wavenumber
`k` be positive. Take real amplitudes `a ≠ 0` and `b` and a nonnegative frequency `ω`. Put
`θ = kx − ωt`, `η = a cos θ` and `φ = b cosh(k(z+H))/cosh(kH) sin θ`, with no transverse
variation. The pair solves the classical linearised gravity-wave problem exactly when
`ω = √(gk tanh(kH))` and `b = ga / √(gk tanh(kH))`.

Here `x,t` range over the reals and `−H ≤ z ≤ 0`. Both fields are jointly C¹ up to the
boundaries. The potential is spatially C² and harmonic inside, its vertical derivative
vanishes on the bed, and `ηₜ = φ_z`, `φₜ = −gη` at the top. Velocity is the gradient of `φ`.
The formulas extend smoothly, so ordinary derivatives on the faces give the interior traces.
In Lean, division by zero, a real square root on negative input and `deriv` at a point of
nondifferentiability give zero. The radicand and denominators here are positive. Both
implications, including the exclusion of zero frequency for a solution, are derived here.

Source: D. Tong, *Fluid Mechanics*, Cambridge lecture notes, 10 June 2026, §4.1.2,
(4.9)–(4.11), pp. 115–116 and the amplitude equations and dispersion law on p. 117
(not read; unverified). [H. Lamb, *Hydrodynamics* (6th ed., Art. 228, (4)–(5), p. 364;
Art. 229, (4), p. 366 and (10)–(12), p. 369)][lamb1932hydrodynamics] (not read; unverified). -/
theorem travelling_gravity_wave {H g k a ω b : ℝ} (hH : 0 < H) (hg : 0 < g) (hk : 0 < k)
    (ha : a ≠ 0) (hω : 0 ≤ ω) :
    let θ (x t : ℝ) := k * x - ω * t
    let V (z : ℝ) := cosh (k * (z + H)) / cosh (k * H)
    let η (x t : ℝ) := a * cos (θ x t)
    let φ (x z t : ℝ) := b * V z * sin (θ x t)
    (ContDiff ℝ 1 (fun u : ℝ × ℝ => η u.1 u.2) ∧
      ContDiffOn ℝ 1 (fun u : ℝ × ℝ × ℝ => φ u.1 u.2.1 u.2.2) (univ ×ˢ Icc (-H) 0 ×ˢ univ) ∧
      (∀ t, ContDiffOn ℝ 2 (fun u : ℝ × ℝ => φ u.1 u.2 t) (univ ×ˢ Ioo (-H) 0)) ∧
      (∀ x z t : ℝ, z ∈ Ioo (-H) 0 →
        deriv (deriv (fun u => φ u z t)) x + deriv (deriv (fun u => φ x u t)) z = 0) ∧
      (∀ x t, HasDerivAt (fun z => φ x z t) 0 (-H)) ∧
      (∀ x t, HasDerivAt (η x) (deriv (fun z => φ x z t) 0) t ∧
        HasDerivAt (φ x 0) (-g * η x t) t)) ↔
      ω = √(g * k * tanh (k * H)) ∧ b = g * a / √(g * k * tanh (k * H)) := by
  intro θ V η φ
  have dt (x t : ℝ) : HasDerivAt (θ x) (-ω) t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul ω).const_sub (k * x)
  have dh (z : ℝ) : HasDerivAt (fun u => k * (u + H)) k z := by
    simpa only [mul_one] using ((hasDerivAt_id' z).add_const H).const_mul k
  have dz (x z t : ℝ) := (((dh z).cosh.div_const (cosh (k * H))).const_mul b).mul_const
    (sin (θ x t))
  -- Compute the three derivatives in the surface equations before imposing either equation.
  have hvel (x t : ℝ) : deriv (fun z => φ x z t) 0 = k * tanh (k * H) * b * sin (θ x t) := by
    refine (dz x 0 t).deriv.trans ?_
    rw [zero_add, tanh_eq_sinh_div_cosh]
    ring
  have dη (x t : ℝ) : HasDerivAt (η x) (ω * a * sin (θ x t)) t := by
    exact ((dt x t).cos.const_mul a).congr_deriv (by ring)
  have dφ (x t : ℝ) : HasDerivAt (φ x 0) (-(ω * b) * cos (θ x t)) t := by
    have hV : V 0 = 1 := by simp [V, (cosh_pos _).ne']
    exact ((dt x t).sin.const_mul (b * V 0)).congr_deriv (by rw [hV]; ring)
  constructor
  · rintro ⟨-, -, -, -, -, hs⟩
    have hkin : ω * a = k * tanh (k * H) * b := by
      let X := π / 2 / k
      have hX : k * X = π / 2 := by unfold X; field_simp
      have he := (dη X 0).unique (hs X 0).1
      rw [hvel] at he
      simpa [θ, hX] using he
    have hdyn : ω * b = g * a := by
      simpa [η, θ] using (dφ 0 0).unique (hs 0 0).2
    have hdisp := dispersion_from_surface_conditions ω g k H a b ha hkin hdyn
    have hpos := dispersion_positive ω g k H a b hg hk hH ha hkin hdyn
    rw [← hdisp, sqrt_sq hω]
    exact ⟨rfl, (eq_div_iff (sq_pos_iff.mp hpos)).mpr ((mul_comm b ω).trans hdyn)⟩
  · rintro ⟨hfreq, hb⟩
    have ht : 0 < tanh (k * H) := by
      rw [tanh_eq_sinh_div_cosh]
      exact div_pos (sinh_pos_iff.mpr (mul_pos hk hH)) (cosh_pos _)
    have hw : 0 < ω := by rw [hfreq]; exact sqrt_pos.mpr (by positivity)
    have hsq : ω ^ 2 = g * k * tanh (k * H) := by rw [hfreq, sq_sqrt (by positivity)]
    have hdyn : ω * b = g * a := by
      rw [mul_comm, ← eq_div_iff hw.ne', hfreq]
      exact hb
    have hkin : ω * a = k * tanh (k * H) * b := by
      apply mul_left_cancel₀ hw.ne'
      linear_combination a * hsq - k * tanh (k * H) * hdyn
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold η θ
      fun_prop
    · apply ContDiff.contDiffOn
      unfold φ V θ
      fun_prop
    · intro t
      apply ContDiff.contDiffOn
      unfold φ V θ
      fun_prop
    · intro x z t _
      have dx (u : ℝ) : HasDerivAt (fun v => θ v t) k u := by
        simpa [θ] using ((hasDerivAt_id' u).const_mul k).fun_sub (hasDerivAt_const u (ω * t))
      rw [funext fun u => ((dx u).sin.const_mul (b * V z)).deriv,
        funext fun u => (dz x u t).deriv,
        (((dx x).cos.mul_const k).const_mul (b * V z)).deriv,
        (((((dh z).sinh.mul_const k).div_const (cosh (k * H))).const_mul b).mul_const
          (sin (θ x t))).deriv]
      unfold V
      ring
    · intro x t
      exact (dz x (-H) t).congr_deriv (by simp)
    · intro x t
      rw [hvel, ← hkin]
      refine ⟨dη x t, (dφ x t).congr_deriv ?_⟩
      rw [hdyn]
      unfold η
      ring

end EarthScience
