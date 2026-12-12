/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CarterSubgroup
import Mathlib.GroupTheory.SpecificGroups.Dihedral

open DihedralGroup Subgroup

private abbrev D := DihedralGroup 0
private abbrev K : Subgroup D := zpowers (sr 0)

-- The reflection has order two, so its powers are precisely the identity and itself.
private theorem mem_reflection_subgroup (g : D) : g ∈ K ↔ g = 1 ∨ g = sr 0 := by
  have h : IsOfFinOrder (sr 0 : D) := orderOf_pos_iff.mp (by simp)
  rw [h.mem_zpowers_iff_mem_range_orderOf, orderOf_sr,
    show Finset.range 2 = {0, 1} by decide]
  simp

-- Conjugating `sr 0` by `r i` or `sr i` yields a reflection with index `-2i` or `2i`.
-- It lies in K only when `i = 0`.
private theorem reflection_normalizer_le : normalizer (K : Set D) ≤ K := by
  intro g hg
  have h := (mem_normalizer_iff.mp hg (sr 0)).mp (mem_zpowers _)
  have h' := (mem_reflection_subgroup _).mp h
  rw [mem_reflection_subgroup]
  cases g with
  | r i =>
    simp only [r_mul_sr, inv_r, sr_mul_r, zero_sub, one_def, sr.injEq, reduceCtorEq,
      false_or, r.injEq] at h' ⊢
    rw [← two_mul] at h'
    exact Or.inl (neg_eq_zero.mp ((mul_eq_zero.mp h').resolve_left two_ne_zero))
  | sr i =>
    simp only [sr_mul_sr, inv_sr, r_mul_sr, zero_sub, one_def, sr.injEq, reduceCtorEq,
      false_or, sub_neg_eq_add, ← two_mul] at h' ⊢
    exact (mul_eq_zero.mp h').resolve_left two_ne_zero

-- A proper subgroup in an infinite, nonnilpotent ambient group can be Carter.
example : K.IsCarterSubgroup :=
  (isCarterSubgroup_iff_normalizer_le K).mpr ⟨CommGroup.isNilpotent, reflection_normalizer_le⟩

-- The whole group normalizes itself, but its trivial center rules out nilpotence.
example : ¬ (⊤ : Subgroup D).IsCarterSubgroup := by
  intro h
  have hnil : Group.IsNilpotent D := Group.isNilpotent_top.mp
    ((isCarterSubgroup_iff_normalizer_le _).mp h).1
  exact Group.IsNilpotent.center_ne_bot D center_eq_bot_of_zero

-- The trivial subgroup is nilpotent, but its normalizer is the entire group.
example : ¬ (⊥ : Subgroup D).IsCarterSubgroup := by
  intro h
  have hn := ((isCarterSubgroup_iff_normalizer_le _).mp h).2
  rw [normalizer_eq_top, top_le_iff] at hn
  exact bot_ne_top hn

-- In the trivial group, the trivial subgroup is both nilpotent and self-normalizing.
example : (⊥ : Subgroup (Multiplicative (ZMod 1))).IsCarterSubgroup := by
  apply (isCarterSubgroup_iff_normalizer_le _).mpr
  exact ⟨Group.isNilpotent_of_subsingleton, (Subsingleton.elim _ _).le⟩
