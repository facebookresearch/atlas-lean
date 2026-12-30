/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeGroup.FixedInertia.Transfer
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace FreeGroup.FixedInertia.Tests

-- With no ambient generators every action is trivial. Even an arbitrary basis
-- of the intersection with the subgroup on the empty set has no entries.
example {L : Type} (c : FreeGroupBasis L (↥((⊤ : Subgroup (FreeGroup Empty)) ⊓
    Subgroup.closure ((∅ : Finset (FreeGroup Empty)) : Set _)))) : IsEmpty L := by
  classical
  let a := FreeGroupBasis.ofFreeGroup Empty
  let H : Subgroup (FreeGroup Empty) := ⊤
  let b := a.map (Subgroup.topEquiv).symm
  have hb : SmallDefect (fun t => (b t).val) := by
    intro k
    exact ⟨Unit, inferInstance, Representation.trivial ℝ _ _,
      by simp [defect, Module.finrank_pi_fintype]⟩
  constructor
  intro j
  let i : Unit ↪ L := ⟨fun _ => j, fun _ _ _ => rfl⟩
  suffices Fintype.card Unit ≤ (∅ : Finset (FreeGroup Empty)).card by simp at this
  refine transfer_bound a ?_ H b hb ∅ c i
  intro I T _ _ w hw τ _ _
  let := Fintype.ofFinite I
  obtain ⟨X, _, ρ, hd⟩ := hw 1
  rw [Nat.mul_one] at hd
  have hI := card_le_of_defect_lt a w ρ hd
  have hτ : τ = 1 := a.ext_hom τ 1 (fun j => j.elim)
  refine ⟨Unit, inferInstance, Representation.trivial ℝ _ _, Representation.trivial ℝ _ _, ?_, ?_⟩
  · rw [hτ]
    intros
    rfl
  · have he : Fintype.card I = 0 := Nat.eq_zero_of_le_zero (by simpa using hI)
    let := Fintype.card_eq_zero_iff.mp he
    simp [defect, Module.finrank_pi_fintype]

end FreeGroup.FixedInertia.Tests
