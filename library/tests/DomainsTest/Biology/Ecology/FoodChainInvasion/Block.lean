/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.FoodChainInvasion.Block

open Domains.Biology.Ecology.StochasticLotkaVolterraFoodChain FoodChainParams

-- The control supplied for the full cut bounds the whole log vector.
example {p : FoodChainParams} (hc : p.InvasionCut p.n) :
    ∃ V K η, p.BlockControl p.n V K η ∧ ∀ y, ‖y‖ ≤ K * V y := by
  obtain ⟨V, K, η, h⟩ := hc.block_control le_rfl
  refine ⟨V, K, η, h, fun y => ?_⟩
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (zero_le_one.trans h.large) (h.nonneg y))).mpr
  exact fun i => h.lower y i i.isLt
