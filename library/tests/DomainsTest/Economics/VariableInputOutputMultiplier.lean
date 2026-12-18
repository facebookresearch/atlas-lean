/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.VariableInputOutputMultiplier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Steady-state comparative statics for the roundabout economy

`DomainsTest.Economics.VariableInputOutputMultiplier.steadyStateComparativeStatics`
uses all four conclusions of
`WantedExt.Economics.VariableInputOutputMultiplierWanted.variableInputOutputMultiplier`
to recover the steady-state share and give explicit formulas for the multiplier's
logarithmic slope, its derivative, and the curvature of log net output. These formulas
retain the dependence on both the factor share and the substitution elasticity, and
check that curvature is positive above unit elasticity and negative below it.

Source: D. R. Baqaee and E. Farhi, "The macroeconomic impact of microeconomic
shocks: beyond Hulten's theorem", Econometrica 87(4):1155–1203, 2019,
https://doi.org/10.3982/ECTA15202: Section 3.2, the roundabout economy, equation
(7) and Proposition 6 (variable IO multiplier).
-/

open WantedExt.Economics.VariableInputOutputMultiplierWanted

namespace DomainsTest.Economics.VariableInputOutputMultiplier

private theorem steadyStateComparativeStatics
    (ω θ ρ ybar xbar : ℝ)
    (hω0 : 0 < ω) (hω1 : ω < 1)
    (hθ : 0 < θ) (hθ1 : θ ≠ 1)
    (hρ : ρ = (θ - 1) / θ)
    (hybar : 0 < ybar)
    (hxbar : xbar = (1 - ω) * ybar)
    (J : Set ℝ) (hJopen : IsOpen J) (h1J : 1 ∈ J)
    (hJord : Set.OrdConnected J) (hJpos : ∀ A ∈ J, 0 < A)
    (xOpt Y : ℝ → ℝ)
    (hxOpt_pos : ∀ A ∈ J, 0 < xOpt A)
    (hY_eq : ∀ A ∈ J,
      Y A = ybar * A * roundaboutF ω ρ (xOpt A / xbar) - xOpt A)
    (hmax : ∀ A ∈ J, ∀ z : ℝ, 0 < z →
      ybar * A * roundaboutF ω ρ (z / xbar) - z ≤ Y A)
    (huniq : ∀ A ∈ J, ∀ z : ℝ, 0 < z →
      ybar * A * roundaboutF ω ρ (z / xbar) - z = Y A → z = xOpt A)
    (hYpos : ∀ A ∈ J, 0 < Y A)
    (hY_diff : DifferentiableOn ℝ Y J ∧ DifferentiableOn ℝ (deriv Y) J) :
    inputShare ybar xbar ω ρ xOpt 1 = 1 - ω ∧
    ioMultiplier Y 1 = 1 / ω ∧
    deriv (ioMultiplier Y) 1 / ioMultiplier Y 1 = (1 - ω) * (θ - 1) / ω ∧
    deriv (ioMultiplier Y) 1 = (1 - ω) * (θ - 1) / ω ^ 2 ∧
    deriv (deriv (fun t => Real.log (Y (Real.exp t)))) 0 =
      (1 - ω) * (θ - 1) / ω ^ 2 ∧
    (0 < deriv (deriv (fun t => Real.log (Y (Real.exp t)))) 0 ↔ 1 < θ) ∧
    (deriv (deriv (fun t => Real.log (Y (Real.exp t)))) 0 < 0 ↔ θ < 1) := by
  have h := variableInputOutputMultiplier ω θ ρ ybar xbar hω0 hω1 hθ hθ1 hρ
    hybar hxbar J hJopen h1J hJord hJpos xOpt Y hxOpt_pos hY_eq hmax huniq hYpos hY_diff
  have hnorm := h.2.1
  have hrec := h.1 1 h1J
  rw [hnorm] at hrec
  have hn : 1 - inputShare ybar xbar ω ρ xOpt 1 ≠ 0 := by
    intro hz
    rw [hz, div_zero] at hrec
    exact (one_div_ne_zero hω0.ne') hrec
  have hshare : inputShare ybar xbar ω ρ xOpt 1 = 1 - ω := by
    field_simp [hn, hω0.ne'] at hrec
    linarith
  have helastic := h.2.2.1 1 h1J
  have hsecond := h.2.2.2 1 h1J
  have hslope : deriv (ioMultiplier Y) 1 / ioMultiplier Y 1 =
      (1 - ω) * (θ - 1) / ω := by
    rw [one_mul, hnorm] at helastic
    rw [hnorm, helastic]
    field_simp
  have hderiv : deriv (ioMultiplier Y) 1 = (1 - ω) * (θ - 1) / ω ^ 2 := by
    rw [one_mul, hnorm] at hsecond
    rw [hsecond.2]
    field_simp
  have hcurv : deriv (deriv (fun t => Real.log (Y (Real.exp t)))) 0 =
      (1 - ω) * (θ - 1) / ω ^ 2 := by
    simpa [Real.log_one, one_mul, hderiv] using hsecond.1
  refine ⟨hshare, hnorm, hslope, hderiv, hcurv, ?_, ?_⟩
  · rw [hcurv, div_pos_iff_of_pos_right (sq_pos_of_pos hω0),
      mul_pos_iff_of_pos_left (sub_pos.mpr hω1), sub_pos]
  · rw [← neg_pos, hcurv, ← neg_div, ← mul_neg,
      div_pos_iff_of_pos_right (sq_pos_of_pos hω0),
      mul_pos_iff_of_pos_left (sub_pos.mpr hω1), neg_pos, sub_neg]

end DomainsTest.Economics.VariableInputOutputMultiplier
