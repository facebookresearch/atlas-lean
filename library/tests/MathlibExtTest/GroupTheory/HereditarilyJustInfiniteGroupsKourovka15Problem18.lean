/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.ZMod.QuotientGroup
import MathlibExt.GroupTheory.HereditarilyJustInfiniteGroupsKourovka15Problem18

open MathlibExt.GroupTheory.HereditarilyJustInfiniteGroupsKourovka15Problem18Wanted

-- The refutation gives one group that has no faithful representation over any field.
example : ∃ (G : Type) (_ : Group G), Group.FG G ∧ IsHereditarilyJustInfinite G ∧
    ∀ (K : Type) [Field K] (n : ℕ) (ρ : G →* Matrix.GeneralLinearGroup (Fin n) K),
      ¬ Function.Injective ρ := by
  by_contra! h
  refine fgHereditarilyJustInfiniteIsLinear_refuted fun G _ hG hJ ↦ ?_
  obtain ⟨K, _, n, ρ, hρ⟩ := h G inferInstance hG hJ
  exact ⟨K, inferInstance, n, ρ, hρ⟩

-- Every nontrivial subgroup of the infinite cyclic group is infinite and has finite index.
private theorem finiteIndex_int {H : Subgroup (Multiplicative ℤ)} (hH : H ≠ ⊥) :
    H.FiniteIndex := by
  obtain ⟨⟨x, hx⟩, hx1⟩ := H.ne_bot_iff_exists_ne_one.1 hH
  have h : (Subgroup.zpowers x).index ≠ 0 := by
    have hx0 : x.toAdd ≠ 0 := fun h ↦ hx1 (Subtype.ext h)
    change (AddSubgroup.zmultiples x.toAdd).index ≠ 0
    rwa [Int.index_zmultiples, Int.natAbs_ne_zero]
  have : (Subgroup.zpowers x).FiniteIndex := ⟨h⟩
  exact Subgroup.finiteIndex_of_le (Subgroup.zpowers_le.2 hx)

private theorem infinite_int {H : Subgroup (Multiplicative ℤ)} (hH : H ≠ ⊥) : Infinite H := by
  obtain ⟨x, hx⟩ := H.ne_bot_iff_exists_ne_one.1 hH
  exact Infinite.of_injective _ (injective_zpow_iff_not_isOfFinOrder.2
    (not_isOfFinOrder_of_isMulTorsionFree hx))

-- The infinite cyclic group is hereditarily just infinite.
example : IsHereditarilyJustInfinite (Multiplicative ℤ) := by
  refine ⟨inferInstance, fun g hg ↦ ?_, fun N _ hN ↦ ⟨infinite_int hN, fun M _ hM ↦ ?_⟩⟩
  · have h : Subgroup.zpowers (g ^ 2) ≠ ⊥ := by
      rw [Ne, Subgroup.zpowers_eq_bot]
      exact fun h ↦ hg (pow_eq_one_iff_left two_ne_zero |>.1 h)
    refine ⟨Subgroup.zpowers (g ^ 2), inferInstance, finiteIndex_int h, fun hmem ↦ ?_⟩
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hmem
    have h1 : k * (2 * g.toAdd) = g.toAdd := congrArg Multiplicative.toAdd hk
    have h2 : g.toAdd ≠ 0 := hg
    have h3 : k * 2 = 1 := mul_right_cancel₀ h2 (by linarith)
    lia
  · have h := finiteIndex_int (H := M.map N.subtype)
      (by rwa [Ne, Subgroup.map_eq_bot_iff_of_injective _ N.subtype_injective])
    rw [← Subgroup.comap_map_eq_self_of_injective N.subtype_injective M]
    change ((M.map N.subtype).subgroupOf N).FiniteIndex
    infer_instance

-- An infinite simple group is not residually finite, so it is not hereditarily just infinite.
example (G : Type*) [Group G] [IsSimpleGroup G] [Infinite G] : ¬ IsHereditarilyJustInfinite G := by
  rintro ⟨-, h, -⟩
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨N, hN, hfin, hgN⟩ := h g hg
  obtain rfl | rfl := hN.eq_bot_or_eq_top
  · exact hfin.index_ne_zero (by rw [Subgroup.index_bot, Nat.card_eq_zero_of_infinite])
  · exact hgN (Subgroup.mem_top g)

-- A product of two infinite groups is not just infinite.
example (G H : Type*) [Group G] [Group H] [Infinite G] [Infinite H] :
    ¬ IsJustInfinite (G × H) := by
  rintro ⟨-, h⟩
  have hbot : (MonoidHom.fst G H).ker ≠ ⊥ := by
    obtain ⟨x, hx⟩ := exists_ne (1 : H)
    intro h0
    have : ((1, x) : G × H) ∈ (MonoidHom.fst G H).ker := rfl
    rw [h0, Subgroup.mem_bot] at this
    exact hx (congrArg Prod.snd this)
  have hfin := h _ inferInstance hbot
  refine hfin.index_ne_zero ?_
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 Prod.fst_surjective, Subgroup.card_top,
    Nat.card_eq_zero_of_infinite]
