/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.MarkovProperty

universe u

-- Invariance also applies to a presentation with no generators or relators.
example (P : ∀ (G : Type) [Group G] [Group.IsFinitelyPresented G], Prop)
    (h : Group.IsMarkovProperty P) (G : Type) [Group G] [Group.IsFinitelyPresented G]
    (e : FreeGroup (Fin 0) ≃* G) : P (FreeGroup (Fin 0)) ↔ P G :=
  h.1 _ _ e

-- The empty class has no positive witness.
example : ¬ Group.IsMarkovProperty.{u} (fun _ _ _ => False) := by
  rintro ⟨_, ⟨G, _, _, hG⟩, _⟩
  exact hG

-- For the universal class the identity embeds every proposed obstruction.
example : ¬ Group.IsMarkovProperty.{u} (fun _ _ _ => True) := by
  rintro ⟨_, _, H, _, _, hH⟩
  exact hH H trivial (MonoidHom.id H) Function.injective_id
