/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.DemandCappedPigou
import Mathlib.Tactic.NormNum

open MathlibExt.GameTheory.Pigou
open scoped NNReal ENNReal

namespace MathlibExtTest.GameTheory.DemandCappedPigou

-- The latency is flat until demand one, then begins to increase.
private def ramp : Latency where
  toFun x := max 1 x
  monotone' _ _ h := max_le_max_left _ h
  continuous_toFun := continuous_const.max continuous_id

private theorem low_ratio {r x : ℝ≥0} (hr : r ≤ 1) (hx : x ≤ r) : ratio ramp r x = 1 := by
  have h1 : ramp r = 1 := max_eq_left hr
  have h2 : ramp x = 1 := max_eq_left (hx.trans hr)
  have hs : splitCost ramp r x = equilibriumCost ramp r := by
    simp [splitCost, equilibriumCost, h1, h2]
  rw [ratio, hs]; split_ifs with h
  · rfl
  · rw [div_self h]; norm_num

-- Capping comparisons at the actual demand changes the numerical bound: all low-demand
-- ratios are at most one, but a split at demand two gives an unrestricted ratio of 4/3.
example : demandBound {ramp} 1 < bound {ramp} := by
  have small : demandBound {ramp} 1 ≤ 1 := by
    refine iSup_le fun c => iSup_le fun r => iSup_le fun x => ?_
    have hc : c.val = ramp := c.property
    rw [hc, low_ratio r.property x.property]
  have large := ratio_le_bound (⟨ramp, rfl⟩ : ({ramp} : Set Latency)) 2 1
  refine lt_of_le_of_lt small (lt_of_lt_of_le ?_ large)
  change 1 < ratio ramp 2 1
  have hr₁ : ramp 1 = 1 := max_self _
  have hr₂ : ramp 2 = 2 := max_eq_right (by norm_num)
  norm_num [ratio, equilibriumCost, splitCost, hr₁, hr₂, ← ENNReal.ofReal_one]

end MathlibExtTest.GameTheory.DemandCappedPigou
