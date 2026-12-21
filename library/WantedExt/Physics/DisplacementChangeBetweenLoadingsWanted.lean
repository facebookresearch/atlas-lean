/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.NNReal.Defs

/-! # Displacement under a change of load -/

open scoped NNReal

namespace WantedExt.Physics

/-- Compare two free floating equilibria of one rigid watertight hull in still water of
uniform density `ρ > 0` under uniform gravity of magnitude `g > 0`. In each state the only
vertical forces are hydrostatic buoyancy and weight, so `ρ g V - M g = 0`. The total masses
`M₀` and `M₁` are positive as a physical condition, though cancellation does not need their
positivity. Each nonnegative `V` is the submerged exterior volume at that state's orientation
and waterline, not necessarily at a common draft.

Then `ρ V₀ = M₀` and `ρ V₁ = M₁`. With the hull unchanged, the signed change in load is
`M₁ - M₀`, and the signed change in volume is `(M₁ - M₀) / ρ`. Adding `m > 0` increases the
volume by `m / ρ`; moving a load without changing total mass preserves the volume.

The source gives the buoyancy law and the mass balance for a floating body. It does not prove
the comparison of two loadings or its special cases.

Source: [W. Moebs, S. J. Ling and J. Sanny, *University Physics Volume 1*
(§14.4, Fig. 14.21 and the submerged-fraction calculation preceding Fig. 14.22)][moebs2016up1]. -/
public theorem_wanted displacement_change_between_loadings {ρ g M₀ M₁ : ℝ} {V₀ V₁ : ℝ≥0}
    (hρ : 0 < ρ) (hg : 0 < g) (_hM₀ : 0 < M₀) (_hM₁ : 0 < M₁)
    (h₀ : ρ * g * (V₀ : ℝ) - M₀ * g = 0) (h₁ : ρ * g * (V₁ : ℝ) - M₁ * g = 0) :
    ρ * (V₀ : ℝ) = M₀ ∧ ρ * (V₁ : ℝ) = M₁ ∧
    (V₁ : ℝ) - (V₀ : ℝ) = (M₁ - M₀) / ρ ∧
    (∀ m : ℝ, 0 < m → M₁ = M₀ + m → (V₁ : ℝ) - (V₀ : ℝ) = m / ρ ∧ V₀ < V₁) ∧
    (M₁ = M₀ → V₁ = V₀)

end WantedExt.Physics
