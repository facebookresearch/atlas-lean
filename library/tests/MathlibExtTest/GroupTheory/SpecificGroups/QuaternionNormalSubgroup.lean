/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.GroupClassesShared
import MathlibExt.GroupTheory.SpecificGroups.QuaternionNormalSubgroup

/-! # The even powers in the normal closure of the second generator of the group of order 16 -/

open QuaternionGroup
open MathlibExt.GroupTheory.GroupClassesShared (IsGeneralizedQuaternion)

example : IsGeneralizedQuaternion (QuaternionGroup 4) :=
  ⟨2, by decide, ⟨MulEquiv.refl _⟩⟩

-- The least normal subgroup containing the second generator already contains the even rotations.
example : Subgroup.zpowers (a 2 : QuaternionGroup 4) ≤ Subgroup.normalClosure {xa 0} := by
  have hy : xa 0 ∈ Subgroup.normalClosure ({xa 0} : Set (QuaternionGroup 4)) :=
    Subgroup.subset_normalClosure (Set.mem_singleton _)
  have hout : ¬ Subgroup.normalClosure {xa 0} ≤ Subgroup.zpowers (a 1 : QuaternionGroup 4) := by
    intro hle
    obtain ⟨j, hj⟩ : ∃ j : ℕ, (a 1 : QuaternionGroup 4) ^ j = xa 0 :=
      mem_powers_iff_mem_zpowers.mpr (hle hy)
    rw [a_one_pow] at hj
    cases hj
  simpa only [a_one_pow, Nat.cast_ofNat] using
    zpowers_sq_le_of_normal_not_le_zpowers 0 (Subgroup.normalClosure {xa 0}) hout
