/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Order.CongruenceSimpleDistributive

/-!
# Tests for congruence-simplicity on chains
-/

open LatticeCon

example (c : LatticeCon (Fin 2)) : c.r = Eq ∨ c.r = ⊤ :=
  ((congruenceSimple_iff_card_eq_two (Fin 2)).mpr (Nat.card_fin 2)).2 c

-- On a singleton the two relations coincide.
example : ¬ (Nontrivial (Fin 1) ∧ ∀ c : LatticeCon (Fin 1), c.r = Eq ∨ c.r = ⊤) := by
  rw [congruenceSimple_iff_card_eq_two, Nat.card_fin]
  decide

-- The forward implication also applies without a finiteness assumption.
example : ¬ ∀ c : LatticeCon ℕ, c.r = Eq ∨ c.r = ⊤ := by
  intro h
  have hcard := (congruenceSimple_iff_card_eq_two ℕ).mp ⟨inferInstance, h⟩
  simp at hcard
