/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.LinearGroupFreePair.Blocks

open MathlibExt.GroupTheory.LinearGroupFreePair

example {G K : Type} [Group G] [Field K] [IsAlgClosed K] {n : ℕ}
    (ρ : G →* Mat n K) (h : Paired ρ) (hi : Function.Injective ρ)
    (hc : ∀ (k : ℕ) [NeZero k] (π : G →* Mat k K), Paired π →
      Submodule.span K (Set.range π) = ⊤ → ∀ x y, Commute (π x) (π y)) :
    ∃ w : FreeGroup ℕ, w ≠ 1 ∧ ∀ f : ℕ → G, FreeGroup.lift f w = 1 := by
  obtain ⟨_, _, hm, hk⟩ := h.kills (by
    intro k _ π hp hs
    refine ⟨1, 1, Nat.one_pos, fun _ hx ↦ ?_⟩
    obtain ⟨x, _, y, _, rfl⟩ := hx
    exact map_commutator_eq_one (hc k π hp hs x y))
  exact hk.law hm hi
