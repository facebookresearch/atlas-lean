/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.ProductAbelianMinimaxKourovka4Problem57ProductAbelianMinimaxDerivedMinimaxHolds
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Data.Fintype.Powerset

/-!
# Tests for the minimax theorem for products of abelian groups
-/

namespace MathlibExtTest.GroupTheory.ProductAbelianMinimaxKourovka4Problem57ProductAbelianMinimaxDerivedMinimaxHolds

open MathlibExt.GroupTheory.ProductAbelianMinimaxKourovka4Problem57Wanted
open DihedralGroup
open scoped commutatorElement

private lemma minimax_of_finite {G : Type} [Group G] [Finite G] (K : Subgroup G)
    (ascending : Bool) :
    IsMinimax K := by
  let H (i : ℕ) : Subgroup G := if i = 0 then ⊥ else K
  refine ⟨1, H, rfl, by simp [H], ?_⟩
  intro i hi
  have he : i = 0 := by omega
  subst i
  change ⊥ ≤ K ∧ ((⊥ : Subgroup G).subgroupOf K).Normal ∧
    (WellFoundedGT (Set.Icc ⊥ K) ∨ WellFoundedLT (Set.Icc ⊥ K))
  have : Finite (Subgroup G) :=
    Finite.of_injective ((↑) : Subgroup G → Set G) SetLike.coe_injective
  refine ⟨bot_le, by rw [Subgroup.bot_subgroupOf]; infer_instance, ?_⟩
  cases ascending
  · exact Or.inr inferInstance
  · exact Or.inl inferInstance

example : IsMinimax (commutator (DihedralGroup 3)) ∧
    commutator (DihedralGroup 3) ≠ ⊥ := by
  let A := Subgroup.zpowers (r (1 : ZMod 3))
  let B := Subgroup.zpowers (sr (0 : ZMod 3))
  have hA (i : ZMod 3) : r i ∈ A := by
    rw [← ZMod.natCast_zmod_val i, ← r_one_pow]
    exact Subgroup.npow_mem_zpowers _ i.val
  have hB : sr (0 : ZMod 3) ∈ B := Subgroup.mem_zpowers _
  have hc (x : DihedralGroup 3) : ∀ y ∈ Subgroup.zpowers x,
      ∀ z ∈ Subgroup.zpowers x, y * z = z * y := by
    rintro y hy z hz
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
    exact (Commute.zpow_zpow_self x m n).eq
  refine ⟨productAbelianMinimaxDerivedMinimax_holds _ A B
    ⟨?_, hc _, hc _, minimax_of_finite A true, minimax_of_finite B false⟩, ?_⟩
  · intro g
    cases g with
    | r i => exact ⟨r i, hA i, 1, B.one_mem, (mul_one _).symm⟩
    | sr i => exact ⟨r (-i), hA (-i), sr 0, hB, by simp [r_mul_sr]⟩
  · intro h
    have hmem : ⁅r (1 : ZMod 3), sr 0⁆ ∈ commutator (DihedralGroup 3) :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    rw [h, Subgroup.mem_bot, commutatorElement_def, r_mul_sr, inv_r,
      sr_mul_r, inv_sr, sr_mul_sr, one_def] at hmem
    exact (by decide : (0 - (0 - 1 + -1) : ZMod 3) ≠ 0) (r.inj hmem)

end MathlibExtTest.GroupTheory.ProductAbelianMinimaxKourovka4Problem57ProductAbelianMinimaxDerivedMinimaxHolds
