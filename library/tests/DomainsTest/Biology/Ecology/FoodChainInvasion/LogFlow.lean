/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.FoodChainInvasion.LogFlow

open Domains.Biology.Ecology.StochasticLotkaVolterraFoodChain FoodChainParams Set

-- At a restart, the new input starts at the old path's log level.
example {p : FoodChainParams} {u q : ℝ → State p} {s T : ℝ} (hs : 0 ≤ s)
    (h : p.Segment u q T) : ∃ v, v 0 = p.levels u q s ∧
      p.Segment v (fun t => q (s + t) - q s) (T - s) := by
  exact ⟨_, by simp [levels], h.restart hs⟩

-- A zero-length segment leaves the log levels unchanged.
example {p : FoodChainParams} {u q : ℝ → State p} (h : p.Segment u q 0) :
    p.levels u q 0 = u 0 := by
  funext i
  simp [levels, logStep, h.start]
