/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.PairedSubdegrees
import Mathlib.Algebra.Group.Action.End
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.ZMod.Basic

/-! # Paired subdegrees for the symmetric group and pair reversal in cyclic actions -/

open MulAction

-- Two distinct point stabilizers in the natural action on three letters.
example :
    (orbit (stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3)) (1 : Fin 3)).ncard =
      (orbit (stabilizer (Equiv.Perm (Fin 3)) (1 : Fin 3)) (0 : Fin 3)).ncard :=
  (paired_subdegrees_and_even_card_iff (Equiv.Perm (Fin 3)) (Fin 3)).1 0 1

-- An even cyclic group acting by left translation reverses some pair.
example : ∃ x y : Multiplicative (ZMod 4), x ≠ y ∧
    (y, x) ∈ orbit (Multiplicative (ZMod 4)) (x, y) := by
  apply (paired_subdegrees_and_even_card_iff (Multiplicative (ZMod 4)) _).2.mp
  rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  decide

-- In the regular action of order three even a single off-diagonal reversal is impossible.
example (x y : Multiplicative (ZMod 3)) (hxy : x ≠ y) :
    (y, x) ∉ orbit (Multiplicative (ZMod 3)) (x, y) := by
  intro h
  have hd := (paired_subdegrees_and_even_card_iff (Multiplicative (ZMod 3))
    (Multiplicative (ZMod 3))).2.mpr ⟨x, y, hxy, h⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card] at hd
  exact (by decide : ¬ 2 ∣ 3) hd
