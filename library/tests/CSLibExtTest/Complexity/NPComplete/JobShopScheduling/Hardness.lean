/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.JobShopScheduling.Hardness

/-! Tests for the two-window construction and the SAT reduction. -/

namespace MetaMathlibExt.Complexity.NPComplete.JobShopScheduling

open BitstringEncoding

-- All weights vanish. The separator alone still has a positive deadline.
example : JobShopSchedulingFeasible (3, [[(0, 2), (1, 1), (0, 3)]], 1) := by
  apply (twoWindowShop_feasible_iff [0, 0]).mpr
  exact ⟨[], List.nil_sublist _, rfl⟩

-- Removing the zero must leave both occurrences of 2, one for each window.
example : JobShopSchedulingFeasible
    (3, [[(4, 2), (1, 1), (4, 3)], [(4, 1)], [(4, 1)]], 9) := by
  apply (twoWindowShop_feasible_iff [2, 0, 2]).mpr
  exact ⟨[2], (List.nil_sublist _).cons_cons 2, rfl⟩

-- A decoded odd total gives a well-formed no-instance, not a decoding failure.
example : jobShopSchedulingDec (bitEncode (twoWindowShop [2] 1)) = false := by
  have hw : WellFormed (twoWindowShop [2] 1) := by unfold WellFormed twoWindowShop; decide
  have hn : ¬ JobShopSchedulingFeasible (twoWindowShop [2] 1) := by
    intro h
    obtain ⟨s, _, he⟩ := (twoWindowShop_feasible_iff [1]).mp h
    change s.sum * 2 = 1 at he
    omega
  simp [jobShopSchedulingDec, hw, hn]

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec jobShopSchedulingDec :=
  satDec_polyManyOneRed_jobShopScheduling

end MetaMathlibExt.Complexity.NPComplete.JobShopScheduling
