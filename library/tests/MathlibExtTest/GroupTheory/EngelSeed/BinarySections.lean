/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.EngelSeed.BinarySections

open MathlibExt.GroupTheory.EngelSeed

-- The first witness has order exactly two, not merely order dividing two.
example : ∃ (H : Type) (_ : Group H), Infinite H ∧ Group.FG H ∧ IsPGroup 2 H ∧
    ∃ a : H, orderOf a = 2 ∧ a ∉ Subgroup.center H := by
  obtain ⟨H, grp, inf, fg, two, a, b, ha, hn⟩ := exists_twoGroup
  refine ⟨H, grp, inf, fg, two, a, ?_, fun h => hn ((Subgroup.mem_center_iff.mp h b).symm)⟩
  exact orderOf_eq_prime (by rw [sq, ha]) (fun e => hn (by rw [e, one_mul, mul_one]))
