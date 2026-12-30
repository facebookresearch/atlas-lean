/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FreeProductRank

import Mathlib.GroupTheory.SpecificGroups.Cyclic

open Monoid.Coprod

universe u v w

section Pages

variable {A : Type u} {B : Type v} [Group A] [Group B] [Group.FG A] [Group.FG B]

/-- The lower bound for a finite set `S`, with factors in different universes. -/
example {S : Set (A ∗ B)} (hfin : S.Finite) (hS : Subgroup.closure S = ⊤) :
    Group.rank A + Group.rank B ≤ S.ncard := by
  rw [Set.ncard_eq_toFinset_card S hfin]
  exact Group.rank_add_rank_le_card hfin.toFinset (by simpa using hS)

/-- The upper bound is attained: some generating set has exactly `r(A) + r(B)` elements. -/
example : ∃ S : Finset (A ∗ B), Subgroup.closure (S : Set (A ∗ B)) = ⊤ ∧
    S.card = Group.rank A + Group.rank B := by
  obtain ⟨S, hS, hle⟩ := Group.exists_closure_eq_top_and_card_le_rank_add_rank A B
  exact ⟨S, hS, hle.antisymm (Group.rank_add_rank_le_card S hS)⟩

/-- The rank formula does not depend on the proof that the free product is finitely generated. -/
example (h : Group.FG (A ∗ B)) : @Group.rank (A ∗ B) _ h = Group.rank A + Group.rank B :=
  Group.rank_coprod A B

end Pages

/-- A trivial factor has rank zero. -/
example {B : Type v} [Group B] [Group.FG B] : Group.rank (PUnit.{u + 1} ∗ B) = Group.rank B := by
  rw [Group.rank_coprod, Group.rank_eq_zero, zero_add]

/-- Both factors may be trivial. -/
example : Group.rank (PUnit.{u + 1} ∗ PUnit.{v + 1}) = 0 := by
  rw [Group.rank_coprod, Group.rank_eq_zero, Group.rank_eq_zero]

/-- Three factors. -/
example {A : Type u} {B : Type v} {C : Type w} [Group A] [Group B] [Group C] [Group.FG A]
    [Group.FG B] [Group.FG C] :
    Group.rank ((A ∗ B) ∗ C) = Group.rank A + Group.rank B + Group.rank C := by
  rw [Group.rank_coprod, Group.rank_coprod]

/-- The free product of two nontrivial cyclic groups, such as the infinite dihedral group, needs two
generators. -/
example {A B : Type u} [Group A] [Group B] [IsCyclic A] [IsCyclic B] [Nontrivial A] [Nontrivial B]
    [Group.FG A] [Group.FG B] : Group.rank (A ∗ B) = 2 := by
  have h (K : Type u) [Group K] [IsCyclic K] [Nontrivial K] [Group.FG K] : Group.rank K = 1 := by
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := K)
    refine le_antisymm ?_ (Group.rank_pos K)
    simpa using Group.rank_le (S := {g}) (by
      rwa [Finset.coe_singleton, ← Subgroup.zpowers_eq_closure, Subgroup.eq_top_iff'])
  rw [Group.rank_coprod, h, h]
