/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.FoodChainInvasion.Sweep

open Domains.Biology.Ecology.StochasticLotkaVolterraFoodChain FoodChainParams

-- If even the prey cannot invade, no later species has positive invasion rate.
example (p : FoodChainParams) (hn : p.rateGrowth < 0) (i : Fin p.n) :
    p.invasionRate i i.isLt ≤ 0 := by
  have h := p.below_cut 0 (by have := p.hn; omega) (.inl rfl) (by simpa [invasionRate] using hn)
  exact le_of_not_gt fun hi => (Nat.not_lt_zero _) ((h i).mp hi)

-- A positive rate at the top forces the prey to have positive corrected growth.
example (p : FoodChainParams) (h : 0 < p.invasionRate (p.n - 1) (by have := p.hn; omega)) :
    0 < p.rateGrowth := by
  have h0 : 0 < p.n := by have := p.hn; omega
  simpa [invasionRate] using (p.full_cut h ⟨0, h0⟩).mpr h0
