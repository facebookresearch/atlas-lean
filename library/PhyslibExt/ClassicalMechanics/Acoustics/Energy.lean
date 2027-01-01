/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Physlib.Mathematics.Calculus.Divergence
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Energy in linear acoustics

The pressure times the particle velocity transports the quadratic perturbation energy.

## i. Overview

The time derivative of the kinetic term cancels the pressure-gradient contribution to the
flux divergence. The pressure law and continuity equation give the other cancellation.
For a single progressive wave the pressure and longitudinal velocity are proportional, so the
two energy densities agree instantaneously, even for a nonperiodic signal.

## ii. Key results

- `Acoustics.local_energy_conservation`: pointwise balance for the homogeneous acoustic system.
- `Acoustics.plane_wave_energy_partition`: equal energy densities and the directed flux.

## iii. Table of contents

- A. Local balance
- B. Travelling plane waves

## iv. References

ATLAS, *Sound in gases*, articles `local-conservation-of-acoustic-energy` and
`plane-sound-wave-energy`. The articles cite:

- [S. W. Rienstra and A. Hirschberg, *An Introduction to Acoustics* (6 September 2026,
  §§2.2.2, 2.7.1–2.7.2)][rienstra2026acoustics] (not read; unverified).
- [H. Lamb, *Hydrodynamics* (6th ed., 1932, Dover printing 1945,
  Arts. 277, 279–280, 285, 288)][lamb1932hydrodynamics] (not read; unverified).
-/

public section

namespace Acoustics

open scoped Topology

local notation "V" => EuclideanSpace ℝ (Fin 3)

/-! ## A. Local balance -/

/-- **Local conservation of acoustic energy.** Consider a gas at rest with constant equilibrium
values `ρ₀ > 0` for density, `p₀ > 0` for pressure and `c > 0` for adiabatic sound speed.
Take entropy constant in space and time and neglect viscosity and heat conduction. Let `Ω` be
open in `ℝ³` and `I` an open time interval. Suppose the real density, pressure and velocity
perturbations `ρ₁`, `p₁` and `u` are jointly `C¹` on `Ω × I` and satisfy the source-free system
`∂ₜρ₁ = -ρ₀ div u`, `ρ₀ ∂ₜu = -∇p₁` and `p₁ = c² ρ₁` throughout `Ω × I`.

Then at every point of `Ω × I` the energy density `E = ρ₀ ‖u‖² / 2 + p₁² / (2 ρ₀ c²)` and
instantaneous flux `p₁ • u` obey `∂ₜE + div (p₁ • u) = 0`, with spatial gradient and divergence.
No velocity potential is required. The equilibrium pressure drops out of the equations and only
a neighbourhood of each time is used, so `_hp₀` and `_hInterval` retain the physical setting
without entering the calculation.

Source: ATLAS, *Local conservation of acoustic energy*, all three displays; derived here.
The article attributes the acoustic interpretation and balance to [S. W. Rienstra and
A. Hirschberg, *An Introduction to Acoustics* (§2.7.1, p. 30; §2.7.2, (2.77a)–(2.80c),
pp. 30–31)][rienstra2026acoustics] (not read; unverified), with mass and force sources set
to zero here. It cites [H. Lamb, *Hydrodynamics* (Art. 280 (1)–(4), pp. 479–480; Art. 285 (2),
(4)–(6), p. 489; Art. 288 (1)–(3), p. 495)][lamb1932hydrodynamics] (not read; unverified)
for the integrated energies in potential flow with `p₁ = κ s` and `κ = ρ₀ c²`, not for the
local identity. -/
theorem local_energy_conservation {ρ₀ p₀ c : ℝ} (hρ₀ : 0 < ρ₀) (_hp₀ : 0 < p₀) (hc : 0 < c)
    {Ω : Set V} {I : Set ℝ} (hΩ : IsOpen Ω) (hI : IsOpen I) (_hInterval : I.OrdConnected)
    {ρ₁ p₁ : V × ℝ → ℝ} {u : V × ℝ → V}
    (hρ₁ : ContDiffOn ℝ 1 ρ₁ (Ω ×ˢ I)) (hp₁ : ContDiffOn ℝ 1 p₁ (Ω ×ˢ I))
    (hu : ContDiffOn ℝ 1 u (Ω ×ˢ I))
    (hmass : ∀ x ∈ Ω, ∀ t ∈ I,
      deriv (fun s => ρ₁ (x, s)) t = -ρ₀ * divergence ℝ (fun y => u (y, t)) x)
    (hmom : ∀ x ∈ Ω, ∀ t ∈ I,
      ρ₀ • deriv (fun s => u (x, s)) t = -gradient (fun y => p₁ (y, t)) x)
    (hstate : ∀ x ∈ Ω, ∀ t ∈ I, p₁ (x, t) = c ^ 2 * ρ₁ (x, t))
    {x : V} (hx : x ∈ Ω) {t : ℝ} (ht : t ∈ I) :
    deriv (fun s => ρ₀ / 2 * ‖u (x, s)‖ ^ 2 + p₁ (x, s) ^ 2 / (2 * ρ₀ * c ^ 2)) t +
      divergence ℝ (fun y => p₁ (y, t) • u (y, t)) x = 0 := by
  have hxt : Ω ×ˢ I ∈ 𝓝 (x, t) := (hΩ.prod hI).mem_nhds ⟨hx, ht⟩
  have htime : DifferentiableAt ℝ (fun s : ℝ => (x, s)) t := by fun_prop
  have hspace : DifferentiableAt ℝ (fun y : V => (y, t)) x := by fun_prop
  have du := hu.differentiableOn_one.differentiableAt hxt
  have dut : DifferentiableAt ℝ (fun s => u (x, s)) t := du.comp t htime
  have dux : DifferentiableAt ℝ (fun y => u (y, t)) x := du.comp x hspace
  have dpx : DifferentiableAt ℝ (fun y => p₁ (y, t)) x :=
    (hp₁.differentiableOn_one.differentiableAt hxt).comp x hspace
  have dρt : DifferentiableAt ℝ (fun s => ρ₁ (x, s)) t :=
    (hρ₁.differentiableOn_one.differentiableAt hxt).comp t htime
  have dpt : HasDerivAt (fun s => p₁ (x, s))
      (c ^ 2 * (-ρ₀ * divergence ℝ (fun y => u (y, t)) x)) t := by
    rw [← hmass x hx t ht]
    exact (dρt.hasDerivAt.const_mul (c ^ 2)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hI.mem_nhds ht) (hstate x hx))
  have dK := dut.hasDerivAt.norm_sq.const_mul (ρ₀ / 2)
  have dW := (dpt.fun_pow 2).div_const (2 * ρ₀ * c ^ 2)
  have hgrad : gradient (fun y => p₁ (y, t)) x = -(ρ₀ • deriv (fun s => u (x, s)) t) := by
    rw [hmom x hx t ht, neg_neg]
  rw [(dK.fun_add dW).deriv, divergence_smul dpx dux, ← gradient_eq_adjFDeriv dpx, hgrad,
    inner_neg_left, real_inner_smul_left, real_inner_comm (u (x, t))]
  norm_num
  field_simp
  ring

/-! ## B. Travelling plane waves -/

/-- **Energy partition and flux for a single travelling plane sound wave.** Take a uniform ideal
gas at rest with equilibrium density `ρ₀ > 0` and adiabatic sound speed `c > 0`. Use linear
acoustics with no viscosity, heat transfer, body force or mass injection. Fix a unit direction
`n ∈ ℝ³` and a `C¹` profile `U : ℝ → ℝ`. For every position `x ∈ ℝ³` and time `t ∈ ℝ`, put
`u = U (n ⋅ x - c t)`. The velocity is `v = u • n` and the pressure perturbation is `p₁ = ρ₀ c u`
with no additive constant.

The kinetic density `K = ρ₀ ‖v‖² / 2` and compressional density `W = p₁² / (2 ρ₀ c²)` satisfy
`K = W = ρ₀ u² / 2`. The instantaneous flux is `p₁ • v = (ρ₀ c u²) • n`. The hypothesis `_hU`
records the profile class; the calculation uses only its value at the given phase.

Source: ATLAS, *Energy partition and flux for a single travelling plane sound wave*, statement
and normalisation; derived here. The article identifies the densities with the quadratic
integrands of [H. Lamb, *Hydrodynamics* (Art. 277 (8)–(11), p. 477; Art. 279 (4)–(6), p. 479;
Art. 280 (1)–(4) and the equality after (4),
pp. 479–480)][lamb1932hydrodynamics] (not read; unverified) at `s = u/c`, excluding ambient
pressure work. It uses the pressure profile `f = ρ₀ c U` in the
formulas of [S. W. Rienstra and A. Hirschberg, *An Introduction to Acoustics* (§2.2.2, (2.21),
p. 15; §2.7.2, (2.80a)–(2.80b), p. 31)][rienstra2026acoustics] (not read; unverified) to express
them in terms of velocity. -/
theorem plane_wave_energy_partition {ρ₀ c : ℝ} (hρ₀ : 0 < ρ₀) (hc : 0 < c)
    {n : V} (hn : ‖n‖ = 1) {U : ℝ → ℝ} (_hU : ContDiff ℝ 1 U) (x : V) (t : ℝ) :
    let u := U (inner ℝ n x - c * t)
    let v := u • n
    let p₁ := ρ₀ * c * u
    let K := ρ₀ / 2 * ‖v‖ ^ 2
    let W := p₁ ^ 2 / (2 * ρ₀ * c ^ 2)
    K = W ∧ W = ρ₀ * u ^ 2 / 2 ∧ p₁ • v = (ρ₀ * c * u ^ 2) • n := by
  intro u v p₁ K W
  have hW : W = ρ₀ * u ^ 2 / 2 := by
    dsimp only [W, p₁]
    field_simp
  refine ⟨?_, hW, ?_⟩
  · rw [hW]
    dsimp only [K, v]
    rw [norm_smul, hn, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  · dsimp only [p₁, v]
    rw [smul_smul, sq, mul_assoc (ρ₀ * c)]

end Acoustics
