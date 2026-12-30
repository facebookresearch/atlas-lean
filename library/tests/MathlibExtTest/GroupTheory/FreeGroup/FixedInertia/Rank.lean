/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeGroup.FixedInertia.Rank

namespace FreeGroup.FixedInertia.Tests

-- In rank zero even a one-element family cannot have small defect.
example : ¬SmallDefect (fun _ : Unit => (1 : FreeGroup Empty)) := by
  intro h
  obtain ⟨X, _, ρ, hρ⟩ := h 1
  rw [Nat.mul_one] at hρ
  simpa using card_le_of_defect_lt (FreeGroupBasis.ofFreeGroup Empty) _ ρ hρ

-- A tower ending with the full subgroup recovers the first bound.
example {G : Type} [Group G] {H : Subgroup G} (hH : IntersectionBound H) :
    IntersectionBound ((⊤ : Subgroup H).map H.subtype) := by
  apply hH.trans
  exact fun S => ⟨S, le_rfl, (top_inf_eq _).symm⟩

end FreeGroup.FixedInertia.Tests
