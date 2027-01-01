/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.FoodChainInvasion.Fluid

open MathlibExt.Analysis.InnerProductSpace.ShiftFredholmIndex renaming extZeroFun → densityAt
open Domains.Biology.Ecology.StochasticLotkaVolterraFoodChain FoodChainParams

variable {p : FoodChainParams} {q : ℝ → State p}

-- With no positive invasion rates, no limiting cumulative density is positive.
example (h : p.FluidPath 0 q) (ha : p.PrefixAlgebra) (hc : p.InvasionCut 0) : q 1 = 0 := by
  rw [(h.from_zero ha hc (Nat.zero_le _)).1]
  funext i
  simp [equilibrium, densityAt]

-- At an interior cut, the first missing level has the invasion slope and zero density.
example (h : p.FluidPath 0 q) (ha : p.PrefixAlgebra) (i : Fin p.n)
    (hc : p.InvasionCut i.val) : q 1 i = 0 ∧ p.logStep 1 (q 1) i = p.invasionRate i i.isLt := by
  obtain ⟨hq, hs⟩ := h.from_zero ha hc i.isLt.le
  rw [hs, hq]
  simp [equilibrium, densityAt, logSlope]
