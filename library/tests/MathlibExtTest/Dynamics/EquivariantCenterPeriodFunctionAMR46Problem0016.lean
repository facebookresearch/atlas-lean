/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.EquivariantCenterPeriodFunctionAMR46Problem0016

/-!
# Nested orbits for the case n = k = 1

For `n = k = 1`, two nested periodic orbits in the period annulus have distinct
minimal periods.
-/

namespace MathlibExtTest.Dynamics.EquivariantCenterPeriodFunctionAMR46Problem0016

open MathlibExt.Dynamics.EquivariantCenterPeriodFunctionAMR46Problem0016Wanted

example {z₁ z₂ : ℂ} {T : ℝ} (h₁ : z₁ ∈ periodAnnulus 1 1) (h₂ : z₂ ∈ periodAnnulus 1 1)
    (hin : z₁ ∈ connectedComponentIn (orbit 1 1 z₂)ᶜ 0)
    (hT₁ : HasPeriod 1 1 z₁ T) (hT₂ : HasPeriod 1 1 z₂ T) : False :=
  (lt_irrefl T) (periodFunctionDecreasing_holds 1 1 (by decide) (by decide)
    z₁ z₂ T T h₁ h₂ hin hT₁ hT₂)

end MathlibExtTest.Dynamics.EquivariantCenterPeriodFunctionAMR46Problem0016
