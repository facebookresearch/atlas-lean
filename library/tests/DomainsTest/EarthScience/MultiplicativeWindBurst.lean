/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all Domains.EarthScience.MultiplicativeWindBurst

/-!
# Tests for the multiplicative wind-burst model

The Ornstein–Uhlenbeck forcing starts at its initial value, a solution is driven by a Brownian
motion along a continuous path, and a solution satisfies the temperature equation at time `0`.
-/

namespace Domains.EarthScience.MultiplicativeWindBurstTest

open MeasureTheory ProbabilityTheory Domains.EarthScience.MultiplicativeWindBurst
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} {ξ₀ : Ω → ℝ}
  {a b r ε γ ν₀ ν₁ c₁ c₄ : ℝ} {ω : Ω} {Te hw : ℝ → ℝ}

/-- The Ornstein–Uhlenbeck forcing starts at its initial value `ξ₀ ω`. -/
example : ouPathSolution (-c₁) c₄ (ξ₀ ω) (fun u => W (Real.toNNReal u) ω) 0 = ξ₀ ω := by
  simp [ouPathSolution]

/-- The forcing of a solution is driven by a Brownian motion along a continuous path. -/
example (h : IsSolution P W ξ₀ a b r ε γ ν₀ ν₁ c₁ c₄ ω Te hw) :
    IsBrownianReal W P ∧ Continuous (fun t => W t ω) := by
  unfold IsSolution at h
  dsimp only at h
  exact ⟨h.1, h.2.1⟩

/-- A solution satisfies the temperature equation at time `0`, with the wind stress
`b * Te 0 + (ν₀ + ν₁ * max 0 (Te 0)) * ξ₀ ω`. -/
example (h : IsSolution P W ξ₀ a b r ε γ ν₀ ν₁ c₁ c₄ ω Te hw) :
    HasDerivWithinAt Te (-r * (Te 0 - γ * (hw 0 + (b * Te 0 + (ν₀ + ν₁ * max 0 (Te 0)) * ξ₀ ω))))
      (Set.Ici 0) 0 := by
  unfold IsSolution at h
  dsimp only at h
  have h0 := (h.2.2 0 le_rfl).1
  simpa [ouPathSolution] using h0

end Domains.EarthScience.MultiplicativeWindBurstTest
