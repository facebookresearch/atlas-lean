/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.NormNum
import PhyslibExt.EarthScience.GlobalMeanSolarInput

/-!
# Zero-dimensional Budyko–Sellers energy-balance model

A scalar energy balance with temperature-dependent albedo and linear outgoing radiation.

## i. Overview

The global mean incident solar flux is a quarter of the solar constant; the absorbed portion is
one minus the albedo times that flux. The heat capacity times the temperature rate is the net
radiative flux. The model does not assert existence, uniqueness or stability of solutions.

## ii. Key results

- `EarthScience.BudykoSellersModel`: the model parameters, net flux, solutions and equilibria.
- `EarthScience.BudykoSellersModel.equilibrium_feedback`: the derivative and the signs of its two
  contributions at a differentiable equilibrium.

## iii. Table of contents

- A. Scalar energy balance
- B. Radiative feedback slope

## iv. References

- M. I. Budyko, *The effect of solar radiation variations on the climate of the Earth*, Tellus
  21(5) (1969), 611–619, Eqs. (1)–(2), https://doi.org/10.3402/tellusa.v21i5.10109.
- I. P. Longo, R. Obaya and A. M. Sanz, *Nonautonomous modelling in energy balance models of
  climate. Limitations of averaging and climate sensitivity*, Physica D 485 (2026), 135038,
  https://doi.org/10.1016/j.physd.2025.135038; authors' version arXiv:2503.03771v2, §2.1,
  Eq. (2.1), for the zero-dimensional heat balance and absorbed solar input.
-/

@[expose] public section

namespace EarthScience

/-! ## A. Scalar energy balance -/

/-- **Zero-dimensional Budyko–Sellers energy-balance model.** Let `C > 0` be the heat capacity
per unit area, `S > 0` the solar constant, `A, B > 0` the outgoing-radiation coefficients, and
`α : ℝ → ℝ` a continuous, nonincreasing albedo taking values in `[0, 1]`. With temperature in
degrees Celsius and `Q = S / 4 > 0`, the net flux is `F(T) = Q * (1 - α(T)) - (A + B * T)`.
The scalar evolution law is `C * T' = F(T)`; an equilibrium is a zero of `F`. At an equilibrium
where `α` is differentiable, the feedback slope is `-Q * α'(T) - B`, with a nonnegative albedo
contribution and a strictly negative longwave contribution (see `equilibrium_feedback`).

Sources: Budyko (1969), Eqs. (1)–(2), for the linear outgoing law at fixed cloudiness and the
radiative balance; Longo, Obaya and Sanz (2026), authors' version arXiv:2503.03771v2, §2.1,
Eq. (2.1), for the heat-storage equation and absorbed solar input. The model takes constant solar
input and Budyko's linear outgoing law rather than the latter paper's time-dependent radiation.
The derivative and the component sign statements are derived here. -/
structure BudykoSellersModel where
  /-- Effective planetary heat capacity per unit area. -/
  heatCapacity : ℝ
  /-- The heat capacity is positive. -/
  heatCapacity_pos : 0 < heatCapacity
  /-- Solar constant, before global averaging. -/
  solarConstant : ℝ
  /-- The solar constant is positive, equivalently its quarter is positive. -/
  solarConstant_pos : 0 < solarConstant
  /-- Intercept of the outgoing linear longwave flux. -/
  outgoingIntercept : ℝ
  /-- The outgoing intercept is positive. -/
  outgoingIntercept_pos : 0 < outgoingIntercept
  /-- Temperature slope of the outgoing linear longwave flux. -/
  outgoingSlope : ℝ
  /-- The outgoing slope is positive. -/
  outgoingSlope_pos : 0 < outgoingSlope
  /-- Planetary albedo as a function of surface temperature in degrees Celsius. -/
  albedo : ℝ → ℝ
  /-- Albedo is a fraction between zero and one. -/
  albedo_mem : ∀ t, albedo t ∈ Set.Icc 0 1
  /-- Albedo varies continuously with temperature. -/
  albedo_continuous : Continuous albedo
  /-- Albedo does not increase with temperature. -/
  albedo_antitone : Antitone albedo

namespace BudykoSellersModel

variable (m : BudykoSellersModel)

/-- Global mean solar input `Q = S / 4`, with the normalization in
`EarthScience.global_mean_solar_input_eq`. -/
noncomputable def meanSolarInput : ℝ := m.solarConstant / 4

/-- **The global mean solar input is positive.** In the zero-dimensional Budyko–Sellers model, the
global mean solar input $Q = S/4$ is positive, since the solar constant $S$ is.

Source: derived here. -/
lemma meanSolarInput_pos : 0 < m.meanSolarInput := div_pos m.solarConstant_pos (by norm_num)

/-- The net radiative flux: absorbed shortwave input minus the linear outgoing longwave flux.
Source: Budyko (1969), Eqs. (1)–(2), with cloudiness fixed in the outgoing law. -/
noncomputable def netFlux (t : ℝ) : ℝ :=
  m.meanSolarInput * (1 - m.albedo t) - (m.outgoingIntercept + m.outgoingSlope * t)

/-- **Mean solar input as intercepted power over area.** In the zero-dimensional Budyko–Sellers
model with solar constant $S$, the global mean solar input satisfies
$Q = S/4 = (S \cdot \pi R^2)/(4 \pi R^2)$ for every real $R \ne 0$: the power intercepted by a disc
of radius $R$, divided by the area of a sphere of radius $R$.

Source: derived here, from the global mean solar input $S/4$. -/
lemma meanSolarInput_eq_intercepted_div_area {R : ℝ} (hR : R ≠ 0) :
    m.meanSolarInput = (m.solarConstant * (Real.pi * R ^ 2)) / (4 * Real.pi * R ^ 2) :=
  (global_mean_solar_input_eq hR).symm

/-- `T` solves the scalar model on `I` if its derivative within `I` is `F(T) / C` at each time
in `I`, expressing the balance `C * T' = F(T)` with positive heat capacity. This is the same
integral-curve convention as the scalar energy-balance attraction result. -/
def IsSolutionOn (T : ℝ → ℝ) (I : Set ℝ) : Prop :=
  IsIntegralCurveOn T (fun _ u => m.netFlux u / m.heatCapacity) I

/-- An equilibrium temperature is one where the net radiative flux vanishes. -/
def IsEquilibrium (t : ℝ) : Prop := m.netFlux t = 0

/-! ## B. Radiative feedback slope -/

/-- **Feedback slope at an equilibrium.** In the zero-dimensional Budyko–Sellers model with net flux
$F(T) = Q(1 - \alpha(T)) - (A + BT)$, let $T^*$ be an equilibrium, $F(T^*) = 0$, at which the albedo
$\alpha$ is differentiable. Then $F'(T^*) = -Q\,\alpha'(T^*) - B$, where the albedo contribution
$-Q\,\alpha'(T^*)$ is nonnegative and the longwave contribution $-B$ is negative. The sign of
$F'(T^*)$ itself is not asserted, and the computation holds at every point where $\alpha$ is
differentiable.

Source: derived here, from the flux formula and the nonincreasing albedo. -/
lemma equilibrium_feedback {Tstar : ℝ} (_heq : m.IsEquilibrium Tstar)
    (hα : DifferentiableAt ℝ m.albedo Tstar) :
    HasDerivAt m.netFlux (-m.meanSolarInput * deriv m.albedo Tstar - m.outgoingSlope) Tstar ∧
      0 ≤ -m.meanSolarInput * deriv m.albedo Tstar ∧ -m.outgoingSlope < 0 := by
  have hout : HasDerivAt (fun t : ℝ => m.outgoingIntercept + m.outgoingSlope * t)
      m.outgoingSlope Tstar := by
    simpa only [id_eq, mul_one] using
      ((hasDerivAt_id Tstar).const_mul m.outgoingSlope).const_add m.outgoingIntercept
  refine ⟨?_, ?_, neg_neg_of_pos m.outgoingSlope_pos⟩
  · unfold netFlux
    simpa only [Pi.sub_def, mul_neg, neg_mul] using
      ((hα.hasDerivAt.const_sub 1).const_mul m.meanSolarInput).sub hout
  · exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr m.meanSolarInput_pos.le)
      m.albedo_antitone.deriv_nonpos

end BudykoSellersModel
end EarthScience
