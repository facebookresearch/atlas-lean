/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.IsPrimePow
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Solvable
import Mathlib.Data.Nat.Order.Lemmas
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.Sylow

/-! # Indices of maximal subgroups of finite solvable groups -/

namespace Subgroup

variable {G : Type*} [Group G] [Finite G]

private lemma exists_normal_isPrimePow_card (G : Type*) [Group G] [Finite G] [Nontrivial G]
    [Group.IsSolvable G] : ∃ N : Subgroup G, N.Normal ∧ IsPrimePow (Nat.card N) := by
  -- The last nontrivial term of the derived series is abelian.
  obtain ⟨n, hn, hs⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists
    (p := fun n ↦ Subgroup.derivedSeries G n = ⊥) top_ne_bot Group.IsSolvable.solvable
  let D := Subgroup.derivedSeries G n
  have : IsMulCommutative D := commutator_self_eq_bot_iff.mp hs
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (mt card_eq_one.mp hn)
  have : Fact p.Prime := ⟨hp⟩
  -- A Sylow subgroup of D is characteristic in D, hence normal in G.
  let P : Sylow p D := Classical.choice inferInstance
  have : P.Characteristic := P.characteristic_of_normal inferInstance
  refine ⟨P.map D.subtype, inferInstance, ?_⟩
  rw [card_map_of_injective D.subtype_injective, P.card_eq_multiplicity]
  exact hp.isPrimePow.pow (hp.factorization_pos_of_dvd Nat.card_pos.ne' hd).ne'

private lemma index_dvd_card_of_sup_eq_top (H N : Subgroup G) [N.Normal] (h : H ⊔ N = ⊤) :
    H.index ∣ Nat.card N := by
  have hrel : N.relIndex H = N.index := by
    rw [← relIndex_sup_right, h, relIndex_top_right]
  refine ⟨Nat.card ↥(N ⊓ H), Nat.eq_of_mul_eq_mul_left (index_pos (H := N)) ?_⟩
  rw [index_mul_card, mul_left_comm, ← hrel, relIndex_mul_card, index_mul_card]

/-- Let $G$ be a finite solvable group and $M$ a maximal proper subgroup of $G$.
Then the index $[G:M]$, the number of left cosets of $M$ in $G$, equals $p^a$ for some
prime $p$ and integer $a \ge 1$. The trivial group has no maximal proper subgroup.

Source: David S. Dummit and Richard M. Foote, *Abstract Algebra*, 3rd ed., John Wiley & Sons,
2004, ISBN 978-0-471-43334-7. -/
public theorem isPrimePow_index_of_isCoatom_of_isSolvable [Group.IsSolvable G]
    {M : Subgroup G} (hM : IsCoatom M) : IsPrimePow M.index := by
  let π := QuotientGroup.mk' M.normalCore
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective _
  have hker : π.ker = M.normalCore := QuotientGroup.ker_mk' _
  have hle : π.ker ≤ M := hker.le.trans M.normalCore_le
  have : Nontrivial (G ⧸ M.normalCore) := QuotientGroup.nontrivial_iff.mpr
    (ne_top_of_le_ne_top hM.1 M.normalCore_le)
  obtain ⟨N, hN, hcard⟩ := exists_normal_isPrimePow_card (G ⧸ M.normalCore)
  -- The preimage of a nontrivial normal subgroup strictly enlarges the core.
  have hnot : ¬ N.comap π ≤ M := by
    intro h
    apply hcard.ne_one
    apply card_eq_one.mpr
    apply le_bot_iff.mp
    rw [← comap_le_comap_of_surjective hπ, MonoidHom.comap_bot, hker]
    exact normal_le_normalCore.mpr h
  have hsup : M.map π ⊔ N = ⊤ := by
    apply comap_injective hπ
    rw [comap_top]
    exact hM.2 _ (lt_of_le_not_ge (map_le_iff_le_comap.mp le_sup_left)
      fun h ↦ hnot ((comap_mono le_sup_right).trans h))
  apply hcard.dvd _ (mt index_eq_one.mp hM.1)
  rw [← M.index_map_eq hπ hle]
  exact index_dvd_card_of_sup_eq_top _ N hsup

end Subgroup
