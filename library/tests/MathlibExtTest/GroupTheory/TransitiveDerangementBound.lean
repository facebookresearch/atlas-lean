/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.TransitiveDerangementBound
import Mathlib.Algebra.Group.Action.Hom
import Mathlib.Algebra.Group.Prod

/-! # Tests for the Cameron–Cohen bound -/

-- The second factor acts trivially. The bound counts group elements, not distinct permutations.
example (G H : Type*) [Group G] [Finite G] [Nontrivial G] [Group H] [Finite H] :
    Nat.card H ≤ Nat.card {g : G × H // ∀ x : G, g.1 * x ≠ x} := by
  let := MulAction.compHom G (MonoidHom.fst G H)
  have : MulAction.IsPretransitive (G × H) G :=
    MulAction.isPretransitive_compHom (f := MonoidHom.fst G H) fun g => ⟨(g, 1), rfl⟩
  have h := MulAction.card_group_le_card_mul_card_derangements (G × H) G
  rw [Nat.card_prod] at h
  exact Nat.le_of_mul_le_mul_left h Nat.card_pos

-- A singleton action shows why the degree hypothesis is necessary.
example (G X : Type*) [Group G] [Finite G] [Unique X] [MulAction G X] :
    ¬ Nat.card G ≤ Nat.card X * Nat.card {g : G // ∀ x : X, g • x ≠ x} := by
  have : IsEmpty {g : G // ∀ x : X, g • x ≠ x} :=
    ⟨fun g => g.2 default (Subsingleton.elim _ _)⟩
  simp only [Nat.card_of_isEmpty, mul_zero, not_le]
  exact Nat.card_pos
