/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.GroupTheory.Finiteness
import MathlibExt.GroupTheory.GroupClassesShared
import MathlibExt.GroupTheory.PeriodicGroupFiniteMaximalSubgroupKourovka3Problem9

/-!
# Consequences of the existence of an infinite periodic group with a finite maximal subgroup
-/

open MathlibExt.GroupTheory.GroupClassesShared (IsLocallyFinite)
open MathlibExt.GroupTheory.PeriodicGroupFiniteMaximalSubgroupKourovka3Problem9Wanted

/-- The statement in elementary terms. -/
example : ∃ (G : Type) (_ : Group G), Infinite G ∧ (∀ g : G, ∃ n : ℕ, 0 < n ∧ g ^ n = 1) ∧
    ∃ M : Subgroup G, (M : Set G).Finite ∧ M ≠ ⊤ ∧ ∀ K : Subgroup G, M ≤ K → K = M ∨ K = ⊤ := by
  obtain ⟨G, _, hG, hfin, M, hM, hMfin⟩ := existsInfinitePeriodicGroupFiniteMaximalSubgroup_holds
  exact ⟨G, inferInstance, hG, fun g => isOfFinOrder_iff_pow_eq_one.1 (hfin g), M,
    Set.toFinite _, hM.1, fun K hK => (hM.le_iff.1 hK).symm⟩

/-- A finite maximal subgroup and one element outside it generate the group. -/
private theorem fg_of_finite_of_isCoatom {G : Type*} [Group G] {M : Subgroup G} [Finite M]
    (hM : IsCoatom M) : Group.FG G := by
  obtain ⟨g, hg⟩ : ∃ g, g ∉ M := by
    by_contra! h
    exact hM.1 ((Subgroup.eq_top_iff' M).2 h)
  refine Group.fg_iff.2 ⟨insert g M, hM.2 _ (IsConcreteLE.lt_iff_le_and_exists.2 ⟨?_, g, ?_, hg⟩),
    (Set.toFinite _).insert g⟩
  · exact fun x hx => Subgroup.subset_closure (Set.mem_insert_of_mem g hx)
  · exact Subgroup.subset_closure (Set.mem_insert g _)

/-- There is a finitely generated infinite group in which every element has finite order. -/
example : ∃ (G : Type) (_ : Group G), Group.FG G ∧ Infinite G ∧ ∀ g : G, IsOfFinOrder g := by
  obtain ⟨G, _, hG, hfin, M, hM, hMfin⟩ := existsInfinitePeriodicGroupFiniteMaximalSubgroup_holds
  exact ⟨G, inferInstance, fg_of_finite_of_isCoatom hM, hG, hfin⟩

/-- Not every infinite periodic group is an example: in an infinite locally finite group no finite
subgroup is maximal. -/
example {G : Type*} [Group G] [Infinite G] (hG : IsLocallyFinite G) (M : Subgroup G) [Finite M] :
    ¬ IsCoatom M := by
  intro hM
  obtain ⟨-, S, -, hS⟩ := Group.fg_iff'.1 (fg_of_finite_of_isCoatom hM)
  have hfin := hG S
  rw [hS] at hfin
  exact Nat.card_pos.ne' (Subgroup.card_top.trans (Nat.card_eq_zero_of_infinite (α := G)))
