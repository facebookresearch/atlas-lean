/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import MathlibExt.GroupTheory.OneRelatorLocallyIndicableKourovka4Problem10

open MathlibExt.GroupTheory.OneRelatorLocallyIndicableKourovka4Problem10Wanted

-- A trivial group has no nontrivial subgroup, so it is locally indicable.
example {G : Type*} [Group G] [Subsingleton G] : IsLocallyIndicable G :=
  fun H _ hH ↦ (hH (Subsingleton.elim H ⊥)).elim

-- A locally indicable group is torsion-free: the cyclic subgroup of an element of finite order has
-- no homomorphism onto `ℤ`.
theorem not_isOfFinOrder_of_isLocallyIndicable {G : Type*} [Group G] (hG : IsLocallyIndicable G)
    {g : G} (hg : g ≠ 1) : ¬ IsOfFinOrder g := by
  intro h
  obtain ⟨f, hf⟩ := hG (Subgroup.zpowers g)
    (Subgroup.isMulFG_iff.mpr ⟨{g}, by rw [Finset.coe_singleton, Subgroup.zpowers_eq_closure]⟩)
    (by rwa [Ne, Subgroup.zpowers_eq_bot])
  obtain ⟨y, hy⟩ := hf (.ofAdd 1)
  have hy' : IsOfFinOrder (f y) :=
    f.isOfFinOrder (Submonoid.isOfFinOrder_coe.mp (h.of_mem_zpowers y.2))
  exact not_isOfFinOrder_of_isMulTorsionFree (by rw [hy]; decide) hy'

-- For one-relator groups the two properties are therefore equivalent.
example (n : ℕ) (r : FreeGroup (Fin n)) :
    IsLocallyIndicable (FreeGroup (Fin n) ⧸ Subgroup.normalClosure {r}) ↔
      ∀ g : FreeGroup (Fin n) ⧸ Subgroup.normalClosure {r}, g ≠ 1 → ¬ IsOfFinOrder g :=
  ⟨fun h _ hg ↦ not_isOfFinOrder_of_isLocallyIndicable h hg,
    torsionFreeOneRelatorLocallyIndicable_holds n r⟩

-- With the trivial relator the group is free, so the hypothesis holds.
example (n : ℕ) : IsLocallyIndicable (FreeGroup (Fin n) ⧸ Subgroup.normalClosure {1}) := by
  have h1 {x : FreeGroup (Fin n)} (hx : x ∈ Subgroup.normalClosure {1}) : x = 1 := by
    rwa [Subgroup.normalClosure_eq_bot_iff.mpr subset_rfl, Subgroup.mem_bot] at hx
  refine torsionFreeOneRelatorLocallyIndicable_holds n 1 fun g ↦ ?_
  induction g using QuotientGroup.induction_on with
  | H x =>
  intro hx hfin
  obtain ⟨m, hm, hxm⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hxm
  exact hx (by rw [(pow_eq_one_iff_left hm.ne').mp (h1 hxm), QuotientGroup.mk_one])

-- With the relator `x ^ 2` on one generator the group has torsion and is not locally indicable.
example : ¬ IsLocallyIndicable
    (FreeGroup (Fin 1) ⧸ Subgroup.normalClosure {FreeGroup.of (0 : Fin 1) ^ 2}) := by
  let x : FreeGroup (Fin 1) := FreeGroup.of 0
  let φ : FreeGroup (Fin 1) →* Multiplicative (ZMod 2) := FreeGroup.lift fun _ ↦ .ofAdd 1
  have hφ : Subgroup.normalClosure {x ^ 2} ≤ φ.ker :=
    Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr (by
      rw [SetLike.mem_coe, MonoidHom.mem_ker, map_pow, FreeGroup.lift_apply_of]
      decide))
  refine fun h ↦ not_isOfFinOrder_of_isLocallyIndicable h
    (g := (x : FreeGroup (Fin 1) ⧸ Subgroup.normalClosure {x ^ 2})) (fun hx ↦ ?_)
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, two_pos, ?_⟩)
  · have := hφ ((QuotientGroup.eq_one_iff x).mp hx)
    rw [MonoidHom.mem_ker, FreeGroup.lift_apply_of] at this
    exact absurd this (by decide)
  · rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact Subgroup.subset_normalClosure rfl
