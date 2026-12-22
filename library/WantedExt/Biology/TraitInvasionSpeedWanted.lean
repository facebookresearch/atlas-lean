/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.FisherKPPClassification
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt

/-! # Trait invasion in an advancing Fisher–KPP population -/

@[expose] public section

namespace WantedExt.Biology.TraitInvasionSpeedWanted

open Filter Topology
open MathlibExt.Biology.Dynamics.FisherKPP

/-- The step initial trait density: `1 - β / γ` for `x ≤ 0` and `0` for `x > 0`. -/
noncomputable def traitInitialData (β γ x : ℝ) : ℝ :=
  if x ≤ 0 then 1 - β / γ else 0

/-- The invasion speed `max (√2 - β / (√2 γ) (1 + √(1 - γ))) (√(2 (γ - β)))`. -/
noncomputable def invasionSpeed (β γ : ℝ) : ℝ :=
  max (Real.sqrt 2 - β / (Real.sqrt 2 * γ) * (1 + Real.sqrt (1 - γ)))
    (Real.sqrt (2 * (γ - β)))

/-- The profile `ω` translated at speed `√2` with spatial shift `a`: the function
`(t, x) ↦ ω (x + a - √2 t)`. -/
noncomputable def residentWave (ω : ℝ → ℝ) (a t x : ℝ) : ℝ :=
  ω (x + a - Real.sqrt 2 * t)

/-- A bounded nonnegative positive-time solution `w` of the normalized trait equation
`∂ₜ w = (1/2) ∂ₓₓ w + (1 - β - (1 - γ) v - γ w) w`, where `v = residentWave ω a`: for `t > 0`, `w`
is continuous, twice differentiable in `x` and solves the equation, with `0 ≤ w ≤ M` for some `M`.
At time zero `w 0 x = traitInitialData β γ x` for every `x` (including `x = 0`), and
`w t x → traitInitialData β γ x` as `t → 0⁺` for every `x ≠ 0`; continuity or differentiability at
time zero is not required. -/
structure IsTraitSolution (β γ a : ℝ) (ω : ℝ → ℝ) (w : ℝ → ℝ → ℝ) : Prop where
  bounded : ∃ M : ℝ, ∀ t : ℝ, 0 < t → ∀ x : ℝ, 0 ≤ w t x ∧ w t x ≤ M
  continuous : ContinuousOn (Function.uncurry w) (Set.Ioi 0 ×ˢ (Set.univ : Set ℝ))
  space : ∀ t : ℝ, 0 < t → ∀ x : ℝ,
    HasDerivAt (w t) (deriv (w t) x) x ∧
      HasDerivAt (deriv (w t)) (deriv (deriv (w t)) x) x
  equation : ∀ t : ℝ, 0 < t → ∀ x : ℝ,
    HasDerivAt (fun s => w s x)
      ((1 / 2 : ℝ) * deriv (deriv (w t)) x +
        (1 - β - (1 - γ) * residentWave ω a t x - γ * w t x) * w t x) t
  initial : ∀ x : ℝ, w 0 x = traitInitialData β γ x
  initial_trace : ∀ x : ℝ, x ≠ 0 →
    Tendsto (fun t => w t x) (𝓝[>] 0) (𝓝 (traitInitialData β γ x))

/-- Invasion speed of a trait in a spatially advancing Fisher–KPP population.
Here `β` and `γ` are the normalized parameters, with `0 < β < γ < 1`, and the spatial shift `a` is
nonnegative.
The resident profile is an `IsFront` with diffusion `1/2`, growth `1`, and
speed `√2`, so `residentWave ω a` solves `v_t = (1/2) v_xx + v (1 - v)`.
The trait is the bounded nonnegative positive-time solution with the step
initial data, interpreted by its initial trace away from the jump.

For every sufficiently small positive level there are positive logarithmic
shift constants and a large-time threshold giving both invasion estimates,
with the upper estimate uniform over every positive spatial offset.
For each fixed `γ`, sufficiently small positive normalized `β` gives a speed
strictly above `√(2 (γ - β))`, the carrying-capacity resident speed.

Source: Anton Bovier and Lisa Hartung, "The speed of invasion in an advancing
population", Journal of Mathematical Biology 87 (2023), 56,
https://doi.org/10.1007/s00285-023-01989-3; arXiv:2204.11072,
Theorem 2.1 and Section 2. -/
public theorem_wanted trait_invasion_speed
    (β γ a : ℝ) (hβ : 0 < β) (hβγ : β < γ) (hγ : γ < 1) (ha : 0 ≤ a)
    (ω ω' : ℝ → ℝ) (hω : IsFront (1 / 2 : ℝ) 1 (Real.sqrt 2) ω ω')
    (w : ℝ → ℝ → ℝ) (hw : IsTraitSolution β γ a ω w) :
    (∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ C₁ C₂ T : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 1 < T ∧
        ∀ t : ℝ, T ≤ t →
          δ < w t (invasionSpeed β γ * t - C₁ * Real.log t) ∧
            ∀ z : ℝ, 0 < z →
              w t (invasionSpeed β γ * t + C₂ * Real.log t + z) < 1 / t) ∧
    (∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β' : ℝ, 0 < β' → β' < γ → β' < β₀ →
      Real.sqrt (2 * (γ - β')) < invasionSpeed β' γ)

end WantedExt.Biology.TraitInvasionSpeedWanted
