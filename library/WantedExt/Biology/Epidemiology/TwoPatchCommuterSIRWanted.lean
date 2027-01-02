/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Domains.Biology.Epidemiology.TwoPatchCommuterSIR
public import Mathlib.Analysis.ODE.Basic

/-!
# Epidemic threshold for two patches with commuters

The reference point is the fully susceptible equilibrium, not an arbitrary infection-free
state with some immunity. The recovered counts are determined by balance, so the phase space
uses only susceptibles and infectives. The stability statements concern the nonlinear flow
on this phase space, not just eigenvalues of the infected block.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.TwoPatchCommuterSIRWanted

open Domains.Biology.Epidemiology.TwoPatchCommuterSIR
open MathlibExt.Biology.Epidemiology.NextGenerationMatrix (R0)
open Set

/-- **Two-patch commuter SIR threshold.** In each patch the commuter count is between zero
and the home population, inclusive. The departure, return and transmission rates are
nonnegative. The sum of the two movement rates in each patch, the common recovery rate and
both populations present at balance are positive, so all model quotients are defined.

The spectral radius of `F V⁻¹` for the six infected cohorts equals `threshold`, the half-sum
of `q₁₁ + q₂₂` and `√((q₂₂ - q₁₁)² + 4 q₁₂ q₂₁)`. Here `F` uses the fully susceptible
cohort sizes, `V` subtracts movement from recovery, and `q` weights each column's isolated
reproduction number by the infectious time fractions in the two patches.

In each cohort feasibility means `S, I ≥ 0` and `S + I` at most its balanced size. Above
one, feasible trajectories starting arbitrarily close to full susceptibility escape a fixed
neighbourhood. Below one, nearby feasible data admit forward solutions and every feasible
solution from such data satisfies `‖I(t)‖ ≤ C exp(-a t) ‖I(0)‖` with uniform `C, a > 0`.
Distances and norms use the maximum over coordinates. No stability conclusion is imposed
at equality.

The threshold lies between the isolated numbers `Rᵢ = βᵢ / γ` and agrees with their common
value when equal. If `R₁ < R₂`, the weight on `R₁` in the convex combination is in `[0, 1)`
and is the least real zero of `Δ α² - (Δ + q₁₂ + q₂₁) α + q₁₂`, where `Δ = R₂ - R₁`.

Source: ATLAS, *Reproduction number of the two-patch commuter SIR model*
(`af_b273a2c9cb5d47407d384b69`, model, explicit threshold, both corollaries and expansion),
which credits A. Rapaport and I. Mimouni (not read; unverified). -/
theorem_wanted reproductionNumber_threshold (p : Parameters)
    (hc : ∀ i, p.commuters i ∈ Icc 0 (p.home i))
    (hleave : ∀ i, 0 ≤ p.leave i) (hreturn : ∀ i, 0 ≤ p.returnRate i)
    (hm : ∀ i, 0 < p.leave i + p.returnRate i)
    (hβ : ∀ i, 0 ≤ p.β i) (hγ : 0 < p.γ) (hp : ∀ i, 0 < p.present i) :
    let e : State := (p.population, 0)
    let feasible : Set State := {x | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 + x.2 ≤ p.population}
    let solves := fun (x : ℝ → State) (s : Set ℝ) =>
      IsIntegralCurveOn x (fun _ => p.field) s ∧ MapsTo x s feasible
    let R₁ := p.isolated false
    let R₂ := p.isolated true
    let Δ := R₂ - R₁
    let P := fun α : ℝ => α ^ 2 * Δ - α * (Δ + p.q false true + p.q true false) + p.q false true
    R0 (p.infection p.population) p.transition = p.threshold ∧
    (1 < p.threshold → ∃ ε > 0, ∀ δ > 0, ∃ T > 0, ∃ x : ℝ → State,
      solves x (Icc 0 T) ∧ dist (x 0) e < δ ∧ ε ≤ dist (x T) e) ∧
    (p.threshold < 1 → ∃ δ C a : ℝ, 0 < δ ∧ 0 < C ∧ 0 < a ∧
      ∀ y ∈ feasible, dist y e < δ →
        (∃ x : ℝ → State, x 0 = y ∧ solves x (Ici 0)) ∧
        ∀ T ≥ 0, ∀ x : ℝ → State, x 0 = y → solves x (Icc 0 T) →
          ‖(x T).2‖ ≤ C * Real.exp (-(a * T)) * ‖y.2‖) ∧
    (R₁ = R₂ → p.threshold = R₁) ∧
    p.threshold ∈ Icc (min R₁ R₂) (max R₁ R₂) ∧
    (R₁ < R₂ → ∃ α ∈ Ico (0 : ℝ) 1, IsLeast {z | P z = 0} α ∧
      p.threshold = α * R₁ + (1 - α) * R₂)

end WantedExt.Biology.Epidemiology.TwoPatchCommuterSIRWanted
