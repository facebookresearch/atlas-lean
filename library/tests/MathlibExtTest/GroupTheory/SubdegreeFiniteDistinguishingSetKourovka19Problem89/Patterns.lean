/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SubdegreeFiniteDistinguishingSetKourovka19Problem89.Patterns

/-!
# A bound on the order of a subset stabilizer in the regular action
-/

open DistinguishingSet MulAction
open scoped Pointwise

example {C : (G : Type) → [Group G] → Prop} (hC : HasWitnesses C)
    {D : ℕ} (hd : 2 ≤ D) (hr : HasRegularPatterns C D)
    (G : Type) [Group G] [Finite G] (hc : C G) :
    ∃ B : Set G, Nat.card (stabilizer G B) ≤ D ^ 2 := by
  obtain ⟨B, hB⟩ := transitive_small_orbits (X := G) hC hd hr hc
  refine ⟨B, (Nat.card_le_card_of_injective
    (fun g : stabilizer G B => (⟨g • (1 : G), mem_orbit 1 g⟩ :
      orbit (stabilizer G B) (1 : G))) ?_).trans (hB 1)⟩
  intro a b h
  have he : a.val * 1 = b.val * 1 := congrArg Subtype.val h
  exact Subtype.ext (mul_right_cancel he)
