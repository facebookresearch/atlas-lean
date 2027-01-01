/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GroupTheory.SpecificGroups.QuaternionCosetRelations

/-!
# The even-power relations in the group of order sixteen

Use a nontrivial translate of the standard coset generator, not just the generator itself.
-/

open QuaternionGroup

private theorem q16_coset_relations :
    orderOf (a 2 : QuaternionGroup 4) = 4 ∧ (xa 1 : QuaternionGroup 4) ^ 4 = 1 ∧
    (xa 1 : QuaternionGroup 4) * a 2 * (xa 1)⁻¹ = (a 2)⁻¹ ∧
    (xa 1 : QuaternionGroup 4) ^ 2 = (a 2) ^ 2 := by
  apply even_power_coset_relations (n := 4) (by decide) (MulEquiv.refl (QuaternionGroup 4))
    (x := a 1) rfl (a_one_pow 2).symm
  intro hmem
  obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.mpr hmem
  simp only [a_one_pow, reduceCtorEq] at hk

-- The cyclic generator itself does not invert its square.
example : (a 1 : QuaternionGroup 4) ∈ Subgroup.zpowers (a 1) ∧
    (a 1 : QuaternionGroup 4) * a 2 * (a 1)⁻¹ ≠ (a 2)⁻¹ :=
  ⟨Subgroup.mem_zpowers _, by decide⟩
