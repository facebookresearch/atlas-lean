/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.NZeroGroupNTildeGroupKourovka1Problem38
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Tactic.FinCases

open MathlibExt.GroupTheory.NZeroGroupNTildeGroupKourovka1Problem38Wanted
open DihedralGroup Subgroup

private theorem mem_reflection_zpowers {n : ℕ} (x : DihedralGroup n) :
    x ∈ zpowers (sr 0) ↔ x = 1 ∨ x = sr 0 := by
  constructor
  · intro hx
    obtain ⟨z, rfl⟩ := mem_zpowers_iff.mp hx
    rw [← zpow_mod_orderOf, orderOf_sr]
    have h : z % 2 = 0 ∨ z % 2 = 1 := by omega
    rcases h with h | h <;> simp [h]
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact mem_zpowers _

private def modTwo : ZMod 4 →+* ZMod 2 := ZMod.castHom (by omega) _

private def squareParity : DihedralGroup 4 →* Multiplicative (ZMod 2) where
  toFun
    | r i => Multiplicative.ofAdd (modTwo i)
    | sr i => Multiplicative.ofAdd (modTwo i)
  map_one' := modTwo.map_zero
  map_mul' x y := by
    cases x <;> cases y <;> simp only [r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr] <;>
      change modTwo _ = modTwo _ + modTwo _ <;>
      simp [sub_eq_add_neg, ZMod.neg_eq_self_mod_two, add_comm]

-- A reflection in the square group is normal among the even-indexed elements, but need not
-- be normal in the whole group. The tower here has two nontrivial jumps and then stabilizes.
example : ∃ S : Set (Subgroup (DihedralGroup 4)),
    IsNormalSystem S ∧ zpowers (sr 0) ∈ S := by
  let C : Subgroup (DihedralGroup 4) := zpowers (sr 0)
  let V := squareParity.ker
  have hCV : C ≤ V := zpowers_le.mpr (show modTwo 0 = 0 from modTwo.map_zero)
  have hV : (C.subgroupOf V).Normal := by
    apply (normal_subgroupOf_iff hCV).mpr
    intro x y hx hy
    have h : ∀ i : ZMod 4, modTwo i = 0 → i = 0 ∨ i = 2 := by
      intro i hi
      fin_cases i
      · exact Or.inl rfl
      · exact ((by decide : modTwo 1 ≠ 0) hi).elim
      · exact Or.inr rfl
      · exact ((by decide : modTwo 3 ≠ 0) hi).elim
    rcases (mem_reflection_zpowers x).1 hx with rfl | rfl
    · simp
    · cases y with
      | r i =>
        rcases h i hy with rfl | rfl <;> exact mem_zpowers _
      | sr i =>
        rcases h i hy with rfl | rfl <;> exact mem_zpowers _
  let K : ℕ → Subgroup (DihedralGroup 4)
    | 0 => ⊤
    | 1 => V
    | _ + 2 => C
  have hK : Antitone K := by
    apply antitone_nat_of_succ_le
    rintro (_ | _ | i)
    · exact le_top
    · exact hCV
    · exact le_rfl
  have hstep : ∀ i, ((K (i + 1)).subgroupOf (K i)).Normal := by
    rintro (_ | _ | i)
    · exact normal_subgroupOf
    · exact hV
    · exact (normal_subgroupOf_iff le_rfl).2
        fun x y hx hy ↦ C.mul_mem (C.mul_mem hy hx) (C.inv_mem hy)
  exact ⟨_, IsNormalSystem.of_antitone K hK rfl hstep, by
    exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨2, rfl⟩)⟩

-- In the triangle group the same cyclic reflection subgroup has prime index, and conjugation
-- by a rotation takes its generator to a distinct reflection.
example : ¬ IsNTildeGroup (DihedralGroup 3) := by
  let M := zpowers (sr (0 : ZMod 3))
  have hindex : M.index = 3 := by
    rw [index_eq_card_div, DihedralGroup.nat_card]
    change 2 * 3 / Nat.card (zpowers (sr (0 : ZMod 3))) = 3
    rw [Nat.card_zpowers, orderOf_sr]
  intro h
  have hn := h.normal_of_isCoatom (isCoatom_of_index_prime (hindex ▸ Nat.prime_three))
  have hc := hn.conj_mem (sr 0) (mem_zpowers _) (r 1)
  rw [r_mul_sr, inv_r, sr_mul_r] at hc
  rcases (mem_reflection_zpowers _).1 hc with hbad | hbad
  · cases hbad
  · have hh : (0 : ZMod 3) - 1 + -1 = 0 := DihedralGroup.sr.inj hbad
    have hw : (0 : ZMod 3) - 1 + -1 = 1 := by decide
    exact one_ne_zero (hw.symm.trans hh)

example : ¬ nZeroGroupIsNTildeGroup := nZeroGroupIsNTildeGroup_refuted
