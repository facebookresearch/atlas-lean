/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.InfiniteSimpleNotTwoGeneratedKourovka6Problem44
import Mathlib.GroupTheory.Rank
import Mathlib.GroupTheory.SpecificGroups.Cyclic

open MathlibExt.GroupTheory.InfiniteSimpleNotTwoGeneratedKourovka6Problem44Wanted

example : ∃ (G : Type) (_ : Group G), Group.FG G ∧ Infinite G ∧ IsSimpleGroup G ∧
    ∀ a b : G, Subgroup.closure {a, b} ≠ ⊤ :=
  existsFGInfiniteSimpleNotTwoGenerated_holds

-- Some finitely generated infinite simple group has rank at least three.
example : ∃ (G : Type) (_ : Group G) (_ : Group.FG G),
    Infinite G ∧ IsSimpleGroup G ∧ 3 ≤ Group.rank G := by
  obtain ⟨G, _, hG, hinf, hs, h⟩ := existsFGInfiniteSimpleNotTwoGenerated_holds
  refine ⟨G, inferInstance, hG, hinf, hs, ?_⟩
  obtain ⟨S, hS, hS'⟩ := Group.rank_spec G
  by_contra! hlt
  classical
  obtain ⟨T, hST, hT⟩ := Infinite.exists_superset_card_eq S 2 (by omega)
  obtain ⟨a, b, -, rfl⟩ := Finset.card_eq_two.mp hT
  refine h a b (top_le_iff.mp (hS'.ge.trans (Subgroup.closure_mono ?_)))
  simpa using Finset.coe_subset.mpr hST

-- The last condition of the statement fails in a simple group of order two.
example : IsSimpleGroup (Multiplicative (ZMod 2)) ∧
    ∃ a b : Multiplicative (ZMod 2), Subgroup.closure {a, b} = ⊤ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨isSimpleGroup_of_prime_card (p := 2) (Nat.card_zmod 2), .ofAdd 1, 1, ?_⟩
  refine (Subgroup.eq_top_iff' _).mpr fun x => ?_
  have hx : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
  obtain h | h := hx x.toAdd
  · exact Subgroup.subset_closure (Or.inr h)
  · exact Subgroup.subset_closure (Or.inl h)
