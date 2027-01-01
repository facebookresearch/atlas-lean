/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SimpleGroupQuaternionSylowKourovka1Problem80

/-!
# Quaternion Sylow products are not simple

Apply the refutation to a concrete group of order 64. Its whole group is its Sylow two-subgroup,
and the identity on the two quaternion coordinates supplies the required product isomorphism.
-/

open MathlibExt.GroupTheory.SimpleGroupQuaternionSylowKourovka1Problem80Wanted

example : ¬ IsSimpleGroup (Fin 2 → QuaternionGroup 2) := by
  let G := Fin 2 → QuaternionGroup 2
  have hcard : Nat.card (⊤ : Subgroup G) = 2 ^ 6 := by
    rw [Subgroup.card_top, Nat.card_eq_fintype_card]
    simp [G, QuaternionGroup.card]
  have hp : IsPGroup 2 (⊤ : Subgroup G) := IsPGroup.of_card hcard
  let P := hp.toSylow (by simp)
  intro hs
  exact simpleGroupWithQuaternionProductSylow_refuted
    ⟨G, inferInstance, inferInstance, hs, P, 2, by decide, ⟨Subgroup.topEquiv⟩⟩
