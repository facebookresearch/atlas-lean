/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.PeriodicStabilizer.Action

/-! Check the faithfulness criterion on the trivial subgroup and the
two-point criterion in a group with at most one nonidentity element. -/

open MathlibExt.GroupTheory.PeriodicStabilizer

example (G : Type) [Group G] : FaithfulSMul G (G ⧸ (⊥ : Subgroup G)) :=
  faithful (t := 1) fun _ h _ => Subgroup.mem_bot.mp h

example {G : Type} [Group G] {t : G} (h : ∀ x : G, x = 1 ∨ x = t) :
    MulAction.IsMultiplyPretransitive G (G ⧸ (⊥ : Subgroup G)) 2 := by
  apply two_transitive (t := t)
  intro x
  rcases h x with e | e
  · exact .inl (Subgroup.mem_bot.mpr e)
  · exact .inr (by rw [e])
