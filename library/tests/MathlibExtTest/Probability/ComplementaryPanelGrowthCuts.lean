/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ComplementaryPanelGrowthCuts
import Mathlib.Tactic

/-! # Identifying an exponent and two gains from paired power relations

Source: derived here. -/

namespace ComplementaryPanelGrowthCutsTest

-- Two cutoff pairs fit increments one and two, with separate common arm gains.
example : let f := fun i : Bool ↦ if i then (3/4:ℝ) else 1/4
    let g := fun i : Bool ↦ if i then (9/10:ℝ) else 1/10
    ∀ i, (8/5)*(f i)^2=g i ∧ (8/5)*(1-f i)^2=1-g i := by
  intro f g i; cases i <;> norm_num [f,g]

end ComplementaryPanelGrowthCutsTest
