/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.HedgeGainSpread
import Mathlib.Tactic

open Cslib.MachineLearning.Hedge Real

-- Both rounds have spread two, although their levels differ by more than a hundred.
private def days : List (Fin 2 → ℝ) := [![103, 105], ![-22, -24]]

example (i : Fin 2) : expertLoss i days + algLoss (√(8 * log 2 / 2) / 2)
    (days.map fun g j => -g j) (fun _ => 1) ≤ 2 * √(2 * log 2 / 2) := by
  have hs : ∀ g ∈ days, ∀ i j, g i - g j ≤ 2 := by
    intro g hg i j
    simp only [days, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> fin_cases i <;> fin_cases j <;> norm_num
  have len : (days.length : ℝ) = 2 := by norm_num [days]
  simpa only [len, Nat.cast_ofNat] using gain_regret_of_round_spread (by norm_num) days hs i
