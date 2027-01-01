/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GroupTheory.LodhaMooreGroup
import Mathlib.Tactic.NormNum

/-!
# Tests for the Lodha–Moore group

Values of the generators `a`, `b` and `c` at sample points, one on each piece of `b` and of `c`
and at their breakpoints; two values of the inverses of `b` and `c`; membership of the generators
in the group; an element of the group that is increasing; and the inclusion of the group in the
group `H` of the construction `monodGroups` of Monod's groups.
-/

open MathlibExt.GroupTheory.LodhaMoore

/-- The generator `a` sends `0` to `1`. -/
example : lodhaMooreA 0 = 1 := by
  simp

/-- The generator `b` fixes `-1`, and sends `1 / 4` to `1 / 3`, `3 / 4` to `5 / 3` and `2` to
`3`. -/
example : lodhaMooreB (-1) = -1 ∧ lodhaMooreB (1 / 4) = 1 / 3 ∧ lodhaMooreB (3 / 4) = 5 / 3 ∧
    lodhaMooreB 2 = 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [lodhaMooreB_apply] <;> norm_num

/-- At its breakpoints the generator `b` fixes `0`, and sends `1 / 2` to `1` and `1` to `2`. -/
example : lodhaMooreB 0 = 0 ∧ lodhaMooreB (1 / 2) = 1 ∧ lodhaMooreB 1 = 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [lodhaMooreB_apply] <;> norm_num

/-- The generator `c` sends `1 / 2` to `2 / 3`, and fixes `-1`, `2` and its breakpoints `0` and
`1`. -/
example : lodhaMooreC (1 / 2) = 2 / 3 ∧ lodhaMooreC (-1) = -1 ∧ lodhaMooreC 2 = 2 ∧
    lodhaMooreC 0 = 0 ∧ lodhaMooreC 1 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [lodhaMooreC_apply] <;> norm_num

/-- The inverse of `b` sends `2` to `1`, and the inverse of `c` sends `2 / 3` to `1 / 2`. -/
example : lodhaMooreB.symm 2 = 1 ∧ lodhaMooreC.symm (2 / 3) = 1 / 2 := by
  constructor
  · rw [Homeomorph.symm_apply_eq, lodhaMooreB_apply]
    norm_num
  · rw [Homeomorph.symm_apply_eq, lodhaMooreC_apply]
    norm_num

/-- The three generators belong to the Lodha–Moore group. -/
example : lodhaMooreA ∈ lodhaMooreGroup ∧ lodhaMooreB ∈ lodhaMooreGroup ∧
    lodhaMooreC ∈ lodhaMooreGroup :=
  ⟨Subgroup.subset_closure (by simp), Subgroup.subset_closure (by simp),
    Subgroup.subset_closure (by simp)⟩

/-- The element `b c a⁻¹` of the Lodha–Moore group is strictly increasing. -/
example : StrictMono (lodhaMooreB * lodhaMooreC * lodhaMooreA⁻¹) := by
  apply strictMono_of_mem_lodhaMooreGroup
  refine Subgroup.mul_mem _ (Subgroup.mul_mem _ ?_ ?_) (Subgroup.inv_mem _ ?_) <;>
    exact Subgroup.subset_closure (by simp)

open MathlibExt.GroupTheory.MonodGroupsWanted in
/-- The Lodha–Moore group lies in the ambient group `H` of the construction `monodGroups` of
Monod's groups, so the generator `b` does too. -/
example : lodhaMooreGroup ≤ ambientH monodGroups ∧ lodhaMooreB ∈ ambientH monodGroups :=
  ⟨lodhaMooreGroup_le_ambientH _,
    lodhaMooreGroup_le_ambientH _ (Subgroup.subset_closure (by simp))⟩
