/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.PollutionGame
import Mathlib.Tactic

open MathlibExt.GameTheory.PollutionGame

-- A lone purifier gains by stopping when both other firms pollute.
example : ¬ IsEquilibrium 0 0 1 := by
  rw [equilibrium_iff_sorted _ _ _ le_rfl (by exact zero_le_one)]; norm_num

-- At these unequal positive rates all three firms mix, which can never be stable.
example : ¬ IsEquilibrium (⟨1/4, by norm_num⟩ : unitInterval) ⟨1/2, by norm_num⟩
    ⟨3/4, by norm_num⟩ := by
  rw [equilibrium_iff_sorted _ _ _ (by change (1:ℝ)/4 ≤ 1/2; norm_num)
    (by change (1:ℝ)/2 ≤ 3/4; norm_num)]
  norm_num
