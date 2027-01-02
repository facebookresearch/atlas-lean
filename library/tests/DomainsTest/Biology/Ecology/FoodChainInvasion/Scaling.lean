/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.FoodChainInvasion.Scaling

open Filter Topology Domains.Biology.Ecology.StochasticLotkaVolterraFoodChain FoodChainParams

-- No clipping affects the limiting rate at the first lost level, including index zero.
example {p : FoodChainParams} {b x : ℕ → ℝ → State p} {ε τ : ℕ → ℝ} {C : ℝ}
    (i : Fin p.n) (hc : 1 ≤ C) (hcut : p.InvasionCut i.val)
    (hT : Tendsto τ atTop atTop) (hε : Tendsto ε atTop (𝓝 0))
    (hb : ∀ᶠ n in atTop, p.ScaledBounds (b n) (x n) (τ n) C (ε n))
    (ha : ∀ j, Tendsto (fun n => b n 0 j / τ n) atTop (𝓝 0)) :
    Tendsto (fun n => p.levels (b n) (x n) (τ n) i / τ n) atTop (𝓝 (p.invasionRate i i.isLt)) := by
  have h := scaling_rates i.isLt.le hcut hc hT hε hb ha i
  rw [nhds_prod_eq] at h
  simpa [logSlope] using h.snd
