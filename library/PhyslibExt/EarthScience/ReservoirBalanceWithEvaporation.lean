/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic

/-!
# Reservoir water balance with precipitation and evaporation

## i. Overview

This module states the one-step balance constraint in the model of Yassin and coauthors.
It does not impose a separate rule for discharge.

## ii. Key definitions

- `EarthScience.ReservoirBalanceWithEvaporation`: the positive-duration constraint on endpoint
  storages and volumetric rates.
-/

namespace EarthScience

/-- In the reservoir model of Yassin and coauthors, the balance constraint over an interval of
length `Δt > 0` equates the storage change per unit time to the mean inflow minus the mean
discharge plus the mean precipitation minus the mean evaporation. For `j = 0, 1` (start and end),
`Sⱼ` is stored volume, `Iⱼ` is inflow excluding direct precipitation, `Qⱼ` is discharge, `Pⱼ` is
precipitation added directly to the reservoir and `Eⱼ` is evaporation from it. All inputs are
real numbers; the rates use the storage volume unit per time unit of `Δt`.

Source: [F. Yassin, S. Razavi, M. Elshamy, B. Davison, G. Sapriza-Azuri and H. Wheater,
*Representation and improved parameterization of reservoir operation in hydrological and
land-surface models* (§3, p. 3740, equation (1) and the preceding paragraph)][yassin2019reservoir]
(not read; unverified). -/
@[expose] public def ReservoirBalanceWithEvaporation
    (Δt S₀ S₁ I₀ I₁ Q₀ Q₁ P₀ P₁ E₀ E₁ : ℝ) : Prop :=
  0 < Δt ∧
    (S₁ - S₀) / Δt = (I₁ + I₀) / 2 - (Q₁ + Q₀) / 2 + (P₁ + P₀) / 2 - (E₁ + E₀) / 2

end EarthScience
