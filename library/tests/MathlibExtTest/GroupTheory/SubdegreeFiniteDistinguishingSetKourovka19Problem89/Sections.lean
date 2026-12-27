/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SubdegreeFiniteDistinguishingSetKourovka19Problem89.Sections

/-!
# Bounded sections and the two extreme bounds
-/

open DistinguishingSet

example (G : Type) [Group G] [Finite G] : sectionResidual (Nat.card G) G = ⊥ :=
  sectionResidual_eq_bot_of_card le_rfl

example (G : Type) [Group G] [Finite G] (h : sectionResidual 0 G = ⊥) : Subsingleton G := by
  obtain ⟨U, _, _, hu, p, hp⟩ := boundedSection_of_residual_eq_bot h
  have ht (x : U) : x = 1 := hu x fun T _ _ hT => (Nat.card_pos.not_ge hT).elim
  have : Subsingleton U := ⟨fun x y => (ht x).trans (ht y).symm⟩
  exact hp.subsingleton
