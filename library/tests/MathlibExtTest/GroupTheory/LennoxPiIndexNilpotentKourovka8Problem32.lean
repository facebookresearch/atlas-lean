/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.GroupTheory.SpecificGroups.Dihedral
import MathlibExt.GroupTheory.LennoxPiIndexNilpotentKourovka8Problem32

/-!
# The index condition of Lennox's question on examples
-/

open MathlibExt.GroupTheory.HallSubgroupPrimeSetIntersectionKourovka18Problem38Wanted
open MathlibExt.GroupTheory.LennoxPiIndexNilpotentKourovka8Problem32Wanted

/-- The hypothesis on subgroups in `lennoxConditionImpliesNilpotent`. -/
private def IndexCondition (G : Type) [Group G] : Prop :=
  ∀ (π : Set ℕ) (M : Subgroup G), Finite (G ⧸ Subgroup.normalClosure (M : Set G)) →
    IsPiNumber π (Nat.card (G ⧸ Subgroup.normalClosure (M : Set G))) →
      M.index ≠ 0 ∧ IsPiNumber π M.index

/-- The condition holds in every commutative group. -/
example (G : Type) [CommGroup G] : IndexCondition G := by
  intro π M hM hπ
  rw [Subgroup.normalClosure_eq_self M] at hM hπ
  exact ⟨Subgroup.index_ne_zero_of_finite, hπ⟩

/-- A finite group which satisfies the condition is nilpotent: with the empty set for `π`, a
maximal subgroup is its own normal closure. -/
private theorem isNilpotent_of_finite (G : Type) [Group G] [Finite G] (h : IndexCondition G) :
    Group.IsNilpotent G := by
  refine (Group.isNilpotent_of_finite_tfae (G := G)).out 1 3 |>.2 fun M hM => ?_
  rcases hM.le_iff.1 (Subgroup.subset_normalClosure (s := (M : Set G))) with htop | heq
  · have h1 := (h ∅ M inferInstance (by
      rw [htop, ← Subgroup.index_eq_card, Subgroup.index_top]
      exact fun p hp h1 => (hp.one_lt.ne' (Nat.dvd_one.1 h1)).elim)).2
    refine absurd (Subgroup.index_eq_one.1 ?_) hM.1
    by_contra hne
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne
    exact h1 p hp hdvd
  · exact heq ▸ Subgroup.normalClosure_normal

/-- The condition fails in the symmetry group of a triangle, whose centre is trivial. -/
example : ¬ IndexCondition (DihedralGroup 3) := fun h => by
  have := isNilpotent_of_finite _ h
  exact Group.IsNilpotent.center_ne_bot (DihedralGroup 3)
    (DihedralGroup.center_eq_bot_of_odd_ne_one (by decide) (by decide))

/-- Some finitely generated infinite group satisfies the condition and is not nilpotent. -/
example : ∃ (G : Type) (_ : Group G), Group.FG G ∧ Infinite G ∧ IndexCondition G ∧
    ¬ Group.IsNilpotent G := by
  by_contra! hcon
  refine lennoxConditionImpliesNilpotent_refuted fun G _ hG h => ?_
  rcases finite_or_infinite G with hfin | hinf
  · exact isNilpotent_of_finite G h
  · exact hcon G _ hG hinf h
