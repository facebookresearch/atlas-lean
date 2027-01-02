/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SubdegreeFiniteDistinguishingSetKourovka19Problem89.Sampling
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.EquivFin

/-!
# A regular action in which the two columns can be identical
-/

open DistinguishingSet

private abbrev Cyclic := Multiplicative (ZMod 256)

example : ∃ B : Finset Cyclic, 3 * B.card ≤ 512 ∧ fixingSubgroup Cyclic (B : Set Cyclic) = ⊥ := by
  let : Fintype Cyclic := Fintype.ofEquiv (ZMod 256) Multiplicative.ofAdd
  have hc : Fintype.card Cyclic = 256 :=
    (Fintype.card_congr Multiplicative.toAdd).trans (ZMod.card 256)
  have h : Fintype.card Cyclic ^ 2 * 3 < 2 ^ 18 := by rw [hc]; decide
  rw [show 512 = 2 * Fintype.card Cyclic by rw [hc]]
  apply base_of_pairs Cyclic (by decide : 1 < 3) h
  intro x y hxy
  obtain ⟨u⟩ : Nonempty (Fin (3 ^ 2 * 18) ↪ Cyclic) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, hc]; decide)
  refine ⟨u, u, fun i g hg hi _ => hxy ?_⟩
  have he : g = 1 := mul_right_cancel (hi.trans (one_mul (u i)).symm)
  simpa [he] using hg
