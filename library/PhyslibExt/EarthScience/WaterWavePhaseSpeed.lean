/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Filter.Extr
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import MathlibExt.Analysis.SpecialFunctions.ArtanhBounds

/-!
# Phase speeds of surface waves

Finite-depth gravity waves slow down as wavenumber increases; deep-water waves with surface
tension attain their least speed at the reciprocal capillary length.

## i. Overview

For gravity waves we start with the positive frequency from the finite-depth travelling-wave
solution. For capillary–gravity waves we start one step earlier, at the linearised equations
for a liquid below `z = 0`. Sampling the surface conditions a quarter cycle apart gives the
two amplitude equations. The dispersion relation then yields a square measuring the excess
of the fourth power of the speed over its minimum.

## ii. Key results

* `EarthScience.gravity_wave_phase_speed`: strict decrease on the positive half-line.
* `EarthScience.minimum_capillary_gravity_speed`: dispersion, speed and its attained minimum.

## iii. Table of contents

* A. Gravity waves over a flat bed
* B. Capillary–gravity waves in infinite depth

## iv. References

* [H. Lamb, *Hydrodynamics* (6th ed., 1932, Dover printing 1945,
  Arts. 229, 266–267)][lamb1932hydrodynamics] (not read; unverified).
* D. Tong, *Fluid Mechanics*, Cambridge lecture notes, 10 June 2026,
  §4.1.2 (not read; unverified).
* [J. W. M. Bush, *Water Waves* (MIT 18.357, Fall 2010, lecture 19,
  pp. 78–79)][bush2010waterwaves] (not read; unverified).
-/

public section

open Filter Real Set Topology

namespace EarthScience

/-! ## A. Gravity waves over a flat bed -/

/-- **Phase speed of gravity waves and the shallow-water limit** (phase speed statement).
For gravity `g > 0` and depth `H > 0`, take the positive-frequency branch of the linearised
travelling waves. For `k > 0`, the phase speed `ω(k)/k` equals `√((g/k) tanh(kH))`, which
strictly decreases with `k`. No assertion is made at zero: real division by zero and the
square root of a negative real are both zero in Lean. The comparison is derived here.

Source: [H. Lamb, *Hydrodynamics* (6th ed., Art. 229, (4)–(7) and the wavelength comparison,
pp. 366–367)][lamb1932hydrodynamics] (not read; unverified). D. Tong, *Fluid Mechanics*,
Cambridge lecture notes, 10 June 2026, §4.1.2, (4.11), p. 116, comparison before (4.12),
p. 117, and (4.13), p. 118 (not read; unverified). -/
theorem gravity_wave_phase_speed {g H : ℝ} (hg : 0 < g) (hH : 0 < H) :
    let ω (k : ℝ) := √(g * k * tanh (k * H))
    (∀ k : ℝ, 0 < k → 0 < ω k ∧ ω k / k = √(g / k * tanh (k * H))) ∧
    StrictAntiOn (fun k => √(g / k * tanh (k * H))) (Ioi 0) := by
  have ht {x : ℝ} (hx : 0 < x) : 0 < tanh x := by
    simpa only [tanh_zero] using strictMono_tanh hx
  intro ω
  constructor
  · intro k hk
    refine ⟨sqrt_pos.mpr (mul_pos (mul_pos hg hk) (ht (mul_pos hk hH))), ?_⟩
    unfold ω
    rw [show g / k * tanh (k * H) = g * k * tanh (k * H) / k ^ 2 by field_simp,
      sqrt_div' _ (sq_nonneg k), sqrt_sq hk.le]
  have hratio : StrictAntiOn (fun x : ℝ => tanh x / x) (Ioi 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_
    · intro x hx
      exact ((hasDerivAt_tanh x).fun_div (hasDerivAt_id' x)
        (mem_Ioi.mp hx).ne').continuousAt.continuousWithinAt
    intro x hx
    have hx' := mem_Ioi.mp (interior_subset hx)
    rw [((hasDerivAt_tanh x).fun_div (hasDerivAt_id' x) hx'.ne').deriv, mul_one]
    -- The strict artanh bound at tanh x gives x * tanh' x < tanh x.
    have hb := artanh_lt_div_one_sub_sq (ht hx') (tanh_lt_one x)
    rw [artanh_tanh, lt_div_iff₀ (by nlinarith [ht hx', tanh_lt_one x])] at hb
    apply div_neg_of_neg_of_pos _ (sq_pos_of_pos hx')
    linarith
  intro k₁ hk₁ k₂ hk₂ hlt
  have h₁ := mul_pos (mem_Ioi.mp hk₁) hH
  have h₂ := mul_pos (mem_Ioi.mp hk₂) hH
  apply sqrt_lt_sqrt (mul_pos (div_pos hg hk₂) (ht h₂)).le
  have scale (k : ℝ) (hk : 0 < k) :
      g / k * tanh (k * H) = g * H * (tanh (k * H) / (k * H)) := by field_simp
  rw [scale k₂ hk₂, scale k₁ hk₁]
  exact mul_lt_mul_of_pos_left (hratio h₁ h₂ (mul_lt_mul_of_pos_right hlt hH)) (mul_pos hg hH)

/-! ## B. Capillary–gravity waves in infinite depth -/

/-- **Minimum phase speed of deep-water capillary–gravity waves.** In the linearisation about
rest under constant exterior pressure, let gravity `g`, density `ρ` and tension `γ` be positive.
For each `k > 0` suppose `ω k > 0` and a nonzero elevation `a cos(kx − ωt)` with potential
`b exp(kz) sin(kx − ωt)` solve the irrotational, incompressible inviscid equations below.
The potential is harmonic for `z < 0`; both velocity components tend to zero as `z → -∞` at
fixed `x,t`. At `z = 0` the elevation's time derivative is the vertical velocity, and that of
the potential is `γ/ρ` times the second horizontal derivative of the elevation minus `g` times
the elevation. The surface equations alone determine the frequency for this ansatz.

Then `ω² = gk + γk³/ρ` and `ω/k = √(g/k + γk/ρ)`. The minimum over positive wavenumbers is
`(4gγ/ρ)^(1/4)`, attained at `1/ℓ` with `ℓ = √(γ/(ρg))`. Derived here. Real division by zero,
`sqrt` on negative arguments and `deriv` at nondifferentiability points return zero. All
denominators and radicands used here are positive; derivatives use the smooth extensions of
the given formulas, so the vertical derivative at the surface agrees with the trace from below.

Source: [H. Lamb, *Hydrodynamics* (6th ed., Art. 266, (1)–(5), (14) and the free surface,
pp. 456–458; Art. 267, (1)–(7), pp. 458–459)][lamb1932hydrodynamics] (not read; unverified).
[J. W. M. Bush, *Water Waves* (MIT 18.357, Fall 2010, lecture 19, (19.4), p. 78 and the
infinite-depth case, capillary length and minimum before (19.5),
p. 79)][bush2010waterwaves] (not read; unverified). -/
theorem minimum_capillary_gravity_speed {g ρ γ : ℝ} (hg : 0 < g) (hρ : 0 < ρ) (hγ : 0 < γ)
    (ω : ℝ → ℝ) (hmode : ∀ k : ℝ, 0 < k → 0 < ω k ∧ ∃ a b : ℝ, a ≠ 0 ∧
      let θ (x t : ℝ) := k * x - ω k * t
      let η (x t : ℝ) := a * cos (θ x t)
      let φ (x z t : ℝ) := b * exp (k * z) * sin (θ x t)
      (∀ x z t : ℝ, z < 0 → deriv (deriv (fun y => φ y z t)) x +
        deriv (deriv (fun y => φ x y t)) z = 0) ∧
      (∀ x t : ℝ, Tendsto (fun z => (deriv (fun y => φ y z t) x, deriv (fun y => φ x y t) z))
        atBot (𝓝 (0, 0))) ∧
      (∀ x t : ℝ, HasDerivAt (η x) (deriv (fun z => φ x z t) 0) t ∧
        HasDerivAt (φ x 0) (γ / ρ * deriv (deriv (fun y => η y t)) x - g * η x t) t)) :
    let c (k : ℝ) := ω k / k
    let ℓ := √(γ / (ρ * g))
    (∀ k : ℝ, 0 < k → ω k ^ 2 = g * k + γ * k ^ 3 / ρ ∧ c k = √(g / k + γ * k / ρ)) ∧
    0 < 1 / ℓ ∧ IsMinOn c (Ioi 0) (1 / ℓ) ∧ c (1 / ℓ) = (4 * g * γ / ρ) ^ (1 / 4 : ℝ) := by
  intro c ℓ
  have hdisp (k : ℝ) (hk : 0 < k) : ω k ^ 2 = g * k + γ * k ^ 3 / ρ := by
    obtain ⟨-, a, b, ha, h⟩ := hmode k hk
    -- Only the surface equations constrain the frequency of these explicit modes.
    obtain ⟨-, -, hs⟩ := h
    have htime (x : ℝ) := ((hasDerivAt_id' (0 : ℝ)).const_mul (ω k)).const_sub (k * x)
    have hkin : a * ω k = b * k := by
      let X := π / 2 / k
      have hX : k * X = π / 2 := by unfold X; field_simp
      have hz := (((hasDerivAt_id' (0 : ℝ)).const_mul k).exp.const_mul b).mul_const
        (sin (k * X - ω k * 0))
      have he := ((htime X).cos.const_mul a).unique (hs X 0).1
      rw [hz.deriv] at he
      simpa [hX] using he
    have hdyn : -(b * ω k) = γ / ρ * (-(a * k ^ 2)) - g * a := by
      have hx (x : ℝ) := (hasDerivAt_id' x).const_mul k
      have hxx : deriv (deriv (fun y => a * cos (k * y - ω k * 0))) 0 = -(a * k ^ 2) := by
        have hprofile : (fun y => a * cos (k * y - ω k * 0)) = fun y => a * cos (k * y) := by simp
        rw [hprofile, funext fun x => ((hx x).cos.const_mul a).deriv]
        refine (((hx 0).sin.neg.mul_const (k * 1)).const_mul a).deriv.trans ?_
        simp only [mul_zero, cos_zero]
        ring
      have he := ((htime 0).sin.const_mul (b * exp (k * 0))).unique (hs 0 0).2
      rw [hxx] at he
      simpa using he
    apply mul_right_cancel₀ ha
    linear_combination ω k * hkin - k * hdyn
  have hc (k : ℝ) (hk : 0 < k) : 0 < c k := div_pos (hmode k hk).1 hk
  have hsq (k : ℝ) (hk : 0 < k) : c k ^ 2 = g / k + γ * k / ρ := by
    unfold c
    rw [div_pow, hdisp k hk]
    field_simp
  have hℓ : 0 < ℓ := by unfold ℓ; positivity
  have hk₀ : 0 < 1 / ℓ := by positivity
  refine ⟨fun k hk => ⟨hdisp k hk, ?_⟩, hk₀, ?_⟩
  · rw [← hsq k hk, sqrt_sq (hc k hk).le]
  have hfour (k : ℝ) (hk : 0 < k) :
      c k ^ 4 = 4 * g * γ / ρ + (g / k - γ * k / ρ) ^ 2 := by
    rw [show 4 = 2 * 2 by rfl, pow_mul, hsq k hk]
    field_simp
    ring
  have heq : g / (1 / ℓ) = γ * (1 / ℓ) / ρ := by
    have he : ℓ ^ 2 = γ / (ρ * g) := sq_sqrt (by positivity)
    field_simp at he ⊢
    linear_combination he
  have hmin : c (1 / ℓ) ^ 4 = 4 * g * γ / ρ := by
    rw [hfour _ hk₀, heq]
    simp
  constructor
  · refine isMinOn_iff.mpr fun k hk => ?_
    apply (pow_le_pow_iff_left₀ (hc _ hk₀).le (hc k hk).le (by decide : 4 ≠ 0)).mp
    rw [hmin, hfour k hk]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · rw [← hmin, one_div (4 : ℝ)]
    exact (Real.pow_rpow_inv_natCast (hc _ hk₀).le (by decide : 4 ≠ 0)).symm

end EarthScience
