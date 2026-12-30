/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Order.DavisCompleteness

/-! # Tests for Davis's characterization of complete lattices -/

-- No bounds need to be assumed: the empty set supplies both.
example {α : Type*} [Lattice α] (h : ∀ f : α →o α, ∃ x, Function.IsFixedPt f x) :
    ∃ b t : α, IsBot b ∧ IsTop t := by
  obtain ⟨⟨b, hb⟩, ⟨t, ht⟩⟩ := (Lattice.fixedPointProperty_iff_complete α).mp h ∅
  exact ⟨b, t, isLUB_empty_iff.mp hb, isGLB_empty_iff.mp ht⟩

-- The natural numbers have no greatest element, so the fixed-point property fails.
example : ¬ ∀ f : ℕ →o ℕ, ∃ x, Function.IsFixedPt f x := by
  intro h
  obtain ⟨n, hn⟩ := ((Lattice.fixedPointProperty_iff_complete ℕ).mp h Set.univ).1
  exact Nat.not_succ_le_self n (hn.1 (Set.mem_univ n.succ))

-- The converse applies to the inclusion order on an arbitrary power set.
example {α : Type*} (f : Set α →o Set α) : ∃ x, f x = x :=
  (Lattice.fixedPointProperty_iff_complete (Set α)).mpr
    (fun s => ⟨⟨sSup s, isLUB_sSup s⟩, ⟨sInf s, isGLB_sInf s⟩⟩) f
