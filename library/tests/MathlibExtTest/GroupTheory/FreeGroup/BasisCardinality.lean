/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeGroup.BasisCardinality
import Mathlib.SetTheory.Cardinal.Basic

/-!
# Empty and infinite free bases

Compare bases in different universes and compute the size of any free generating set of the free
group on the natural numbers by comparison with its canonical generators.
-/

open Cardinal FreeGroup

example : ¬Nonempty (FreeGroup ℕ ≃* FreeGroup (ULift.{1} Empty)) := by
  simp [nonempty_mulEquiv_iff_lift_cardinalMk_eq]

example (S : Set (FreeGroup ℕ))
    (hS : ∀ {G : Type} [Group G] (f : S → G), ∃! g : FreeGroup ℕ →* G, ∀ s : S, g s = f s) :
    #S = ℵ₀ := by
  rw [← mk_nat, ← mk_range_eq (of : ℕ → FreeGroup ℕ) of_injective]
  apply cardinalMk_eq_of_unique_lift hS
  intro G _ f
  refine ⟨FreeGroup.lift (fun i => f ⟨of i, i, rfl⟩), ?_, ?_⟩
  · rintro ⟨_, i, rfl⟩
    exact lift_apply_of ..
  · intro g hg
    apply ext_hom
    intro i
    rw [lift_apply_of]
    exact hg ⟨of i, i, rfl⟩
