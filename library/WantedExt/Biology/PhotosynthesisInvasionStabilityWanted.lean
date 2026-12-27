/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.PhotosynthesisCompetition

/-! # Invasion stability of the pure equilibria of the photosynthesis competition model -/

@[expose] public section

namespace WantedExt.Biology.PhotosynthesisInvasionStabilityWanted

open Domains.Biology.Ecology.PhotosynthesisCompetition

/-- **Invasion stability of the pure equilibria.** In the competition model of anoxygenic and
oxygenic photosynthesis (`photosynthesisField`) with positive parameters `c`, `f₁`, `f₂`, `a`,
`b` and negligible migration, `u₁ = u₂ = 0`, consider the nonnegative equilibria, the states
`(x₁, x₂, y₁, y₂, z)` with all five coordinates nonnegative at which the vector field vanishes.

1. **Abiotic state.** The only nonnegative equilibrium with `x₁ = x₂ = 0` is
   `(0, 0, f₁, f₂, 0)`.
2. **Anoxygenic equilibrium `E₁`.** If `f₁ f₂ > 1`, there is exactly one nonnegative
   equilibrium with `x₁ > 0` and `x₂ = 0`. At every such equilibrium `z = 0`, and it is stable
   against invasion by cyanobacteria, that is, a rare cyanobacterial population has negative
   per-capita growth rate `c y₂ - 1` there, if and only if `f₁ - f₂ > (c + 1)(c - 1) / c`.
3. **Cyanobacterial equilibrium `E₂`.** If `c f₂ > 1`, there is exactly one nonnegative
   equilibrium with `x₁ = 0` and `x₂ > 0`. At every such equilibrium `z > 0`, and it is stable
   against invasion by anoxygenic bacteria, that is, a rare population of anoxygenic bacteria has
   negative per-capita growth rate `y₁ y₂ - 1` there, if and only if
   `a (c f₂ - 1) > (b + c)(f₁ - c)`.

Stability against invasion is read here as the negative per-capita growth rate of the rare
invader at the equilibrium, its `x`-equation divided by its abundance. The source states the
two conditions as sufficient for stability against invasion (Eqs. (2) and (3)) and derives
them from the signs of `p = c (c - (f₁ - f₂)) - 1` and `q = (b + c)(f₁ - c) - a (c f₂ - 1)` in
its Methods, "Dynamical stability". The source does not prove the uniqueness of the
equilibria among nonnegative states.

Source: J. Olejarz, Y. Iwasa, A. H. Knoll, M. A. Nowak, "The Great Oxygenation Event as a
consequence of ecological dynamics modulated by planetary change", Nature Communications 12
(2021) 3985, Results, "Pure equilibria", Eqs. (2) and (3), and Methods, "Dynamical stability",
Eqs. (6), (7), (9) and (10), https://doi.org/10.1038/s41467-021-23286-7 (PMC8238953). -/
public theorem_wanted invasion_stability_of_pure_equilibria (p : Params) (hu₁ : p.u₁ = 0)
    (hu₂ : p.u₂ = 0) :
    (∀ s : State, IsNonneg s → s.x₁ = 0 → s.x₂ = 0 →
      (photosynthesisField p s = ⟨0, 0, 0, 0, 0⟩ ↔ s = ⟨0, 0, p.f₁, p.f₂, 0⟩)) ∧
    (1 < p.f₁ * p.f₂ → ∃! s : State, IsNonneg s ∧ 0 < s.x₁ ∧ s.x₂ = 0 ∧
      photosynthesisField p s = ⟨0, 0, 0, 0, 0⟩) ∧
    (∀ s : State, IsNonneg s → 0 < s.x₁ → s.x₂ = 0 →
      photosynthesisField p s = ⟨0, 0, 0, 0, 0⟩ →
        s.z = 0 ∧
        (p.c * s.y₂ - 1 < 0 ↔ (p.c + 1) * (p.c - 1) / p.c < p.f₁ - p.f₂)) ∧
    (1 < p.c * p.f₂ → ∃! s : State, IsNonneg s ∧ s.x₁ = 0 ∧ 0 < s.x₂ ∧
      photosynthesisField p s = ⟨0, 0, 0, 0, 0⟩) ∧
    (∀ s : State, IsNonneg s → s.x₁ = 0 → 0 < s.x₂ →
      photosynthesisField p s = ⟨0, 0, 0, 0, 0⟩ →
        0 < s.z ∧
        (s.y₁ * s.y₂ - 1 < 0 ↔ (p.b + p.c) * (p.f₁ - p.c) < p.a * (p.c * p.f₂ - 1)))

end WantedExt.Biology.PhotosynthesisInvasionStabilityWanted
