/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Tactic.NormNum
import PhyslibExt.EarthScience.ReservoirBalanceWithEvaporation

/-! # Checks for the one-step reservoir water balance -/

open EarthScience

-- All four fluxes vary between the endpoints. The net mean inflow is 7.
example : ReservoirBalanceWithEvaporation 2 10 24 8 11 3 5 2 4 1 2 := by
  norm_num [ReservoirBalanceWithEvaporation]

-- Changing only the final storage breaks the balance.
example : ¬ ReservoirBalanceWithEvaporation 2 10 25 8 11 3 5 2 4 1 2 := by
  norm_num [ReservoirBalanceWithEvaporation]

-- Even with zero net flux and no storage change, the duration must be positive.
example : ¬ ReservoirBalanceWithEvaporation 0 10 10 0 0 0 0 0 0 0 0 := by
  norm_num [ReservoirBalanceWithEvaporation]
