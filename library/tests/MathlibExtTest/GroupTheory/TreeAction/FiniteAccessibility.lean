/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.TreeAction.FiniteAccessibility

/-!
# Tests for actions on trees with finite edge stabilizers
-/

open MathlibExt.GroupTheory.TreeAction MulAction

universe v

variable {G : Type v} [Group G]

example [Finite G] : IsTerminal G := by
  intro X _ T h
  exact fixed_vertex h.2.1 h.2.2.1 h.2.2.2.1

example [Group.FG G] {X : Type*} [MulAction G X] {T : SimpleGraph X}
    (h : IsFiniteEdgeSplitting G X T) (x : X) : Group.FG (stabilizer G x) :=
  (Group.fg_iff_subgroup_fg _).mpr (fg_stabilizer h.2.1 h.2.2.1 h.2.2.2.1
    (fun u w huw => h.2.2.2.2 _ ⟨u, w, huw, rfl⟩) x)

example [Group.FG G] (h : ∀ A : Subgroup G, Finite A → Nat.card A ≤ 1) :
    ∃ (X : Type v) (_ : MulAction G X) (T : SimpleGraph X),
      IsFiniteEdgeSplitting G X T ∧ ∀ x : X, IsTerminal (stabilizer G x) := by
  obtain ⟨X, a, T, hT, hs⟩ := finite_accessibility G ⟨1, h⟩
  exact ⟨X, a, T, hT, fun x => (hs x).2⟩

-- The action on the two endpoints of a single edge allows inversions.
example : ¬ IsFiniteEdgeSplitting (Equiv.Perm Bool) Bool ⊤ := by
  intro h
  exact h.2.2.2.1 (Equiv.swap false true) false true (by simp)
    (Equiv.swap_apply_left _ _) (Equiv.swap_apply_right _ _)
