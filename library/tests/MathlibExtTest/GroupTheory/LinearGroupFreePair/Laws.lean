/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.LinearGroupFreePair.Laws

open MathlibExt.GroupTheory.LinearGroupFreePair

example : ∃ w ∈ Values (FreeGroup ℕ) 2 3, w ≠ 1 :=
  Values.exists_ne_one (by decide) 3

example (G : Type) [CommGroup G] :
    ∃ w : FreeGroup ℕ, w ≠ 1 ∧ ∀ f : ℕ → G, FreeGroup.lift f w = 1 := by
  have h : Kills (MonoidHom.id G) 1 1 := by
    intro x hx
    obtain ⟨y, _, z, _, rfl⟩ := hx
    exact map_commutator_eq_one (Commute.all _ _)
  exact (h.mono (one_dvd 2) (le_refl 1)).law (by decide) Function.injective_id
