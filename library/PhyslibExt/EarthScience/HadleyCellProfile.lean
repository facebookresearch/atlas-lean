/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The angular-momentum-conserving potential-temperature profile of a Hadley cell

In the small-angle Boussinesq model of an axisymmetric Hadley cell, the upper branch conserves
equatorial angular momentum and the surface wind vanishes. Integrating the thermal-wind relation
over the depth of the cell then fixes the latitudinal derivative of the vertically averaged
potential temperature, whose drop from its equatorial value is proportional to `φ⁴` and vanishes
when `Ω = 0`.

## i. Overview

The hypotheses are the model's relations, not consequences of dynamics: the small-angle
thermal-wind relation `2 Ω φ ∂u/∂z = -(g / (a θ₀)) ∂θ/∂φ` on `0 ≤ z ≤ H`, zero surface wind and
the small-angle angular-momentum wind `Ω a φ²` at `z = H`. The vertical integral of `∂u/∂z` is
`Ω a φ²` by the fundamental theorem of calculus, and the latitudinal derivative of
`∫₀ᴴ θ dz` is `∫₀ᴴ ∂θ/∂φ dz` by differentiation under the integral sign.

## ii. Key results

- `EarthScience.hadleyCell_angularMomentum_quartic_profile`: the derivative
  `-(2 Ω² a² θ₀ / (g H)) φ³` and the quartic profile of the vertically averaged potential
  temperature.

## iii. Table of contents

- A. The quartic profile

## iv. References

- I. M. Held and A. Y. Hou, *Nonlinear axially symmetric circulations in a nearly inviscid
  atmosphere*, J. Atmos. Sci. 37(3) (1980), 515–533, Section 3 (as cited on the page).
- G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed., Cambridge University Press
  (2017), Section 14.2 (as cited on the page).
-/

@[expose] public section

open MeasureTheory

namespace EarthScience

/-!
## A. The quartic profile
-/

/-- **Angular-momentum-conserving potential-temperature profile of a Hadley cell.**
Let `a, g, H, θ₀ > 0` be the planetary radius, the gravitational acceleration, the tropopause
height and the reference potential temperature, and `Ω` the rotation rate (no sign condition is
needed). Let `u φ z` be the zonal wind and `θ φ z` the potential temperature at latitude `φ` and
height `z`, with `z ↦ u φ z` differentiable on `[0, H]` with continuous derivative `uz φ`, and
`θ` and its latitudinal derivative `θφ` jointly continuous. Assume the small-angle Boussinesq
relations of an axisymmetric cell: the thermal-wind relation
`2 Ω φ · uz φ z = -(g / (a θ₀)) · θφ φ z` for `0 ≤ z ≤ H`, zero surface wind `u φ 0 = 0`, and
the angular-momentum-conserving upper-branch wind `u φ H = Ω a φ²`. Then the vertically averaged
potential temperature `θ_M φ = (1 / H) ∫₀ᴴ θ φ z dz` has derivative
`-(2 Ω² a² θ₀ / (g H)) φ³` at every `φ`, and
`θ_M φ = θ_M 0 - θ₀ (Ω² a² / (2 g H)) φ⁴`.

Source: I. M. Held and A. Y. Hou, *Nonlinear axially symmetric circulations in a nearly inviscid
atmosphere*, J. Atmos. Sci. 37(3) (1980), 515–533, Section 3, and G. K. Vallis, *Atmospheric
and Oceanic Fluid Dynamics*, 2nd ed., Cambridge University Press (2017), Section 14.2 (both as
cited on the page). The proof is derived here. -/
theorem hadleyCell_angularMomentum_quartic_profile {Ω a g H θ₀ : ℝ} (ha : 0 < a) (hg : 0 < g)
    (hH : 0 < H) (hθ₀ : 0 < θ₀) {u uz θ θφ : ℝ → ℝ → ℝ}
    (hu : ∀ φ, ∀ z ∈ Set.Icc 0 H, HasDerivAt (u φ) (uz φ z) z)
    (huz : ∀ φ, ContinuousOn (uz φ) (Set.Icc 0 H))
    (hθ : Continuous (Function.uncurry θ)) (hθφ : Continuous (Function.uncurry θφ))
    (hθd : ∀ φ z, HasDerivAt (fun φ' => θ φ' z) (θφ φ z) φ)
    (hwind : ∀ φ, ∀ z ∈ Set.Icc 0 H, 2 * Ω * φ * uz φ z = -(g / (a * θ₀)) * θφ φ z)
    (hsurf : ∀ φ, u φ 0 = 0) (htop : ∀ φ, u φ H = Ω * a * φ ^ 2) :
    let θM : ℝ → ℝ := fun φ => 1 / H * ∫ z in (0 : ℝ)..H, θ φ z
    ∀ φ, HasDerivAt θM (-(2 * Ω ^ 2 * a ^ 2 * θ₀ / (g * H)) * φ ^ 3) φ ∧
      θM φ = θM 0 - θ₀ * (Ω ^ 2 * a ^ 2 / (2 * g * H)) * φ ^ 4 := by
  intro θM
  have huIcc : Set.uIcc 0 H = Set.Icc 0 H := Set.uIcc_of_le hH.le
  -- The vertical integral of the shear is the upper-branch wind.
  have hint_uz : ∀ φ, ∫ z in (0 : ℝ)..H, uz φ z = Ω * a * φ ^ 2 := by
    intro φ
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := u φ)
      (fun z hz => hu φ z (huIcc ▸ hz)) ((huz φ).intervalIntegrable_of_Icc hH.le), htop, hsurf,
      sub_zero]
  -- Thermal wind turns it into the vertical integral of the latitudinal derivative.
  have hint_θφ : ∀ φ, ∫ z in (0 : ℝ)..H, θφ φ z =
      -(2 * Ω * φ * (a * θ₀) / g) * (Ω * a * φ ^ 2) := by
    intro φ
    rw [← hint_uz φ, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun z hz => ?_
    have hw := hwind φ z (huIcc ▸ hz)
    field_simp at hw ⊢
    linear_combination hw
  -- Differentiation under the integral sign, dominated by a bound on a compact rectangle.
  have hderiv : ∀ φ, HasDerivAt (fun φ => ∫ z in (0 : ℝ)..H, θ φ z)
      (∫ z in (0 : ℝ)..H, θφ φ z) φ := by
    intro φ
    obtain ⟨C, hC⟩ := ((isCompact_closedBall φ 1).prod (isCompact_Icc (a := (0 : ℝ)) (b := H))
      ).exists_bound_of_continuousOn hθφ.continuousOn
    have hmk : ∀ x : ℝ, Continuous fun y : ℝ => (x, y) := fun x =>
      continuous_const.prodMk continuous_id
    have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume) (F := θ) (F' := θφ) (x₀ := φ) (a := 0) (b := H) (bound := fun _ => C)
      (s := Metric.ball φ 1) (Metric.ball_mem_nhds φ one_pos)
      (Filter.Eventually.of_forall fun x => (hθ.comp (hmk x)).aestronglyMeasurable)
      ((hθ.comp (hmk φ)).intervalIntegrable 0 H)
      ((hθφ.comp (hmk φ)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t ht x hx => hC (x, t)
        ⟨Metric.ball_subset_closedBall hx,
          Set.Ioc_subset_Icc_self (by rwa [Set.uIoc_of_le hH.le] at ht)⟩)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun t _ x _ => hθd x t)
    exact h.2
  have hθM : ∀ φ, HasDerivAt θM (-(2 * Ω ^ 2 * a ^ 2 * θ₀ / (g * H)) * φ ^ 3) φ := by
    intro φ
    have h := (hderiv φ).const_mul (1 / H)
    convert h using 1
    rw [hint_θφ]
    field_simp
  refine fun φ => ⟨hθM φ, ?_⟩
  -- The profile plus the quartic term has derivative zero, so it is constant.
  have hG : ∀ x, HasDerivAt (fun φ => θM φ + θ₀ * (Ω ^ 2 * a ^ 2 / (2 * g * H)) * φ ^ 4) 0 x := by
    intro x
    have h4 : HasDerivAt (fun φ : ℝ => θ₀ * (Ω ^ 2 * a ^ 2 / (2 * g * H)) * φ ^ 4)
        (θ₀ * (Ω ^ 2 * a ^ 2 / (2 * g * H)) * (4 * x ^ 3)) x := by
      simpa using (hasDerivAt_pow 4 x).const_mul (θ₀ * (Ω ^ 2 * a ^ 2 / (2 * g * H)))
    convert (hθM x).add h4 using 1
    field_simp
    ring
  have hconst := is_const_of_deriv_eq_zero (fun x => (hG x).differentiableAt)
    (fun x => (hG x).deriv) φ 0
  linarith

end EarthScience
