/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SubdegreeFiniteDistinguishingSetKourovka19Problem89.Triple

/-!
# A base of size at most 2048 for faithful doubly but not triply transitive actions of degree 4096
-/

open DistinguishingSet MulAction

example {G Y : Type} [Group G] [Fintype Y] [MulAction G Y] [FaithfulSMul G Y]
    (h₂ : IsMultiplyPretransitive G Y 2) (h₃ : ¬IsMultiplyPretransitive G Y 3)
    (hn : Fintype.card Y = 4096) :
    ∃ B : Finset Y, B.card ≤ 2048 ∧ fixingSubgroup G (B : Set Y) = ⊥ := by
  obtain ⟨B, hb, hfix⟩ := triple_base G (s := 4) (k := 27) h₂ h₃ (by decide)
    (by rw [hn]; decide) (by rw [hn]; decide)
  exact ⟨B, by omega, hfix⟩
