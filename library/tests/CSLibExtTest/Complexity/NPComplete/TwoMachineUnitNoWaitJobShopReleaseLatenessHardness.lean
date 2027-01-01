/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopReleaseLatenessHardness

/-! # Tests for the two-track reduction to maximum lateness -/

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopReleaseLateness

open BitstringEncoding

-- A zero disappears, but the two equal weights produce distinct jobs. They must overlap:
-- starting at 0 and 1 lets both finish by 5.
example : twoMachineUnitNoWaitJobShopReleaseLatenessDec (bitEncode
    (α := TwoMachineUnitNoWaitJobShopReleaseLatenessInstance)
    ([(1, 4, 0, 0, 0), (1, 4, 0, 0, 0)], 5, 0)) = true :=
  (partitionFeasible_iff_shop [1, 0, 1]).mp ⟨[1], by simp, rfl⟩

-- Odd total: the one job is too long even if it starts immediately.
example : twoMachineUnitNoWaitJobShopReleaseLatenessDec (bitEncode
    (α := TwoMachineUnitNoWaitJobShopReleaseLatenessInstance)
    ([(1, 4, 0, 0, 0)], 3, 0)) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨s, -, he⟩ := (partitionFeasible_iff_shop [1]).mpr h
  simp only [List.sum_cons, List.sum_nil] at he
  omega

-- All-zero inputs give a well-formed empty shop, not a zero-operation job.
example : twoMachineUnitNoWaitJobShopReleaseLatenessDec (bitEncode
    (α := TwoMachineUnitNoWaitJobShopReleaseLatenessInstance) ([], 1, 0)) = true :=
  (partitionFeasible_iff_shop [0, 0]).mp ⟨[], List.nil_sublist _, rfl⟩

example : Cslib.Complexity.PolyManyOneRed
    Cslib.CookLevin.satDec twoMachineUnitNoWaitJobShopReleaseLatenessDec :=
  satDec_polyManyOneRed_twoMachineUnitNoWaitJobShopReleaseLateness

end MetaMathlibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopReleaseLateness
