/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SpecificGroups.Dihedral.Commutators

/-!
# Tests for the commutators of dihedral groups

* $D_4$: the half-turn $r^2$ is a single commutator, and $r$ is not in the commutator subgroup.
* $D_3$: the rotation $r$ is in the commutator subgroup, since $r = (r^2)^2$.
* $D_2$ (below the source's range): the commutator subgroup is trivial, since $r^2 = 1$.
* The source's statement applies to $D_5$.
-/

open DihedralGroup

namespace MathlibExtTest.GroupTheory.SpecificGroups.Dihedral.Commutators

/-- In $D_4$ the half-turn $r^2$ is a single commutator. -/
example : ∃ x y : DihedralGroup 4, x * y * x⁻¹ * y⁻¹ = r 2 := by
  have h := (commutator_eq_zpowers_r_one_sq 4).2
  have hr : r 2 ∈ ((Subgroup.zpowers (r 1 ^ 2) : Subgroup (DihedralGroup 4)) :
      Set (DihedralGroup 4)) := ⟨1, by decide⟩
  rw [← h] at hr
  obtain ⟨x, y, hxy⟩ := hr
  exact ⟨x, y, hxy⟩

/-- In $D_4$ the rotation $r$ is not in the commutator subgroup. -/
example : r 1 ∉ commutator (DihedralGroup 4) := by
  rw [(commutator_eq_zpowers_r_one_sq 4).1, Subgroup.mem_zpowers_iff]
  rintro ⟨k, hk⟩
  rw [r_one_pow, r_zpow, r.injEq] at hk
  have key : ∀ x : ZMod 4, (2 : ZMod 4) * x ≠ 1 := by decide
  exact key k (by rw [← hk]; push_cast; ring)

/-- In $D_3$ the rotation $r$ is in the commutator subgroup. -/
example : r 1 ∈ commutator (DihedralGroup 3) := by
  rw [(commutator_eq_zpowers_r_one_sq 3).1]
  exact ⟨2, by decide⟩

/-- In $D_2$ the commutator subgroup is trivial. -/
example : commutator (DihedralGroup 2) = ⊥ := by
  rw [(commutator_eq_zpowers_r_one_sq 2).1, Subgroup.zpowers_eq_bot]
  decide

/-- The source's statement applies to $D_5$, where $r$ is in the commutator subgroup. -/
example : r 1 ∈ commutator (DihedralGroup 5) := by
  rw [(commutator_eq_zpowers_r_one_sq_of_three_le (n := 5) (by norm_num)).1]
  exact ⟨3, by decide⟩

end MathlibExtTest.GroupTheory.SpecificGroups.Dihedral.Commutators
