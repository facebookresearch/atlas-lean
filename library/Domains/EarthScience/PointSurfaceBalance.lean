/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.EarthScience.WaterEquivalentDepth

import Mathlib.Tactic.Ring

/-!
# Measuring surface balance at a stake

The point surface balance over one interval and its one-material stake estimate from the change
in stake-top-to-surface distance, converted to water equivalent.
-/

namespace WantedExt.EarthScience

/-- **Point surface balance and its one-material stake estimate.** Over one stated interval,
for real surface accumulation `c ≥ 0`, signed surface ablation `a ≤ 0`, and changed-material
mean bulk density `ρ > 0`, the pair `(b, b̂)` is defined by `b = c + a` and
`b̂ = waterEquivalentDepth (some (d₀ - d₁, ρ)) = (ρ / waterDensity) * (d₀ - d₁)`.
The conversion uses the prerequisite's algebraic formula on the signed thickness change,
including negative changes for material removal; `waterDensity = 1000` kg/m³.
Balances are in metres water equivalent, density in kg/m³, and distances and elevations in metres.

The upward vertical elevations `zTop`, `z₀`, and `z₁` use a common datum: `zTop` is the same
stable stake top at both readings, and `z₀`, `z₁` are the corrected initial and final surface
elevations, with downward distances `d₀ = zTop - z₀` and `d₁ = zTop - z₁`.
The supplied corrected measurements must already account for any settling below the initial
surface or stake slippage; their correction procedure and physical units are not modeled in Lean.

Sources: J. G. Cogley et al., *Glossary of Glacier Mass Balance and Related Terms*
(IACS/UNESCO, 2011), “Stake,” figure 13 and continuation, pp. 86–87;
§3.1, “Sign convention”; §§4.2–4.5, table 1 and equation (12); and “Ablation” and
“Accumulation,” pp. 21–22.
https://pure.manchester.ac.uk/ws/portalfiles/portal/37902520/FULL_TEXT.PDF#page=96
https://pure.manchester.ac.uk/ws/portalfiles/portal/37902520/FULL_TEXT.PDF#page=13
https://pure.manchester.ac.uk/ws/portalfiles/portal/37902520/FULL_TEXT.PDF#page=16
https://pure.manchester.ac.uk/ws/portalfiles/portal/37902520/FULL_TEXT.PDF#page=31
USGS, *Gulkana Glacier, 1996 balance year*, table 7, p. 15.
https://pubs.usgs.gov/wri/wri034095/pdf/wrir.03-4095.pdf#page=25 -/
@[expose] public noncomputable def pointSurfaceBalance
    (c a ρ zTop z₀ z₁ d₀ d₁ : ℝ)
    (hc : 0 ≤ c) (ha : a ≤ 0) (hρ : 0 < ρ)
    (hd₀ : d₀ = zTop - z₀) (hd₁ : d₁ = zTop - z₁) :
    {balance : ℝ × ℝ //
      balance.1 = c + a ∧
        balance.2 = (ρ / waterDensity) * (d₀ - d₁) ∧
        balance.2 = waterEquivalentDepth (some (d₀ - d₁, ρ))} :=
  ⟨(c + a, (ρ / waterDensity) * (d₀ - d₁)), rfl, rfl, by
    change ρ / waterDensity * (d₀ - d₁) = ρ * (d₀ - d₁) / waterDensity
    ring⟩

end WantedExt.EarthScience
