/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SemidirectProduct
import MathlibExt.GroupTheory.AbelianByNilpotentResiduallyPKourovka4Problem52

/-!
# Virtual residual `p`-finiteness of the Klein bottle group

The theorem is applied to the fundamental group of the Klein bottle, the semidirect product of two
infinite cyclic groups in which a generator of the second inverts the first. This group is not
residually a finite `3`-group, so the passage to a subgroup of finite index in the theorem is
necessary.
-/

namespace MathlibExtTest.GroupTheory.AbelianByNilpotentResiduallyPKourovka4Problem52

open MathlibExt.GroupTheory.AbelianByNilpotentResiduallyPKourovka4Problem52Wanted
open MathlibExt.GroupTheory.KourovkaNotebookShared (IsResiduallyFiniteP)
open SemidirectProduct

private abbrev C := Multiplicative ℤ

private abbrev inversion : C →* MulAut C := zpowersHom (MulAut C) (MulEquiv.inv C)

private abbrev Klein := C ⋊[inversion] C

private def a : Klein := inl (Multiplicative.ofAdd 1)

private def t : Klein := inr (Multiplicative.ofAdd 1)

private theorem ofAdd_one_zpow (c : C) : (Multiplicative.ofAdd 1 : C) ^ c.toAdd = c := by
  rw [← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]

private theorem fg : Group.FG Klein := by
  refine Group.fg_iff.mpr ⟨{a, t}, eq_top_iff.mpr fun x _ ↦ ?_, Set.toFinite _⟩
  rw [← inl_left_mul_inr_right x, ← ofAdd_one_zpow x.left, ← ofAdd_one_zpow x.right, map_zpow,
    map_zpow]
  exact mul_mem (zpow_mem (Subgroup.subset_closure (by simp [a])) _)
    (zpow_mem (Subgroup.subset_closure (by simp [t])) _)

private theorem eq_one_of_isOfFinOrder (c : C) (hc : IsOfFinOrder c) : c = 1 := by
  by_contra h
  exact not_isOfFinOrder_of_isMulTorsionFree h hc

private theorem torsionFree (x : Klein) (hx : x ≠ 1) : ¬ IsOfFinOrder x := by
  intro h
  have hr : x.right = 1 := eq_one_of_isOfFinOrder _ (MonoidHom.isOfFinOrder rightHom h)
  have hxl : x = inl x.left := by
    conv_lhs => rw [← inl_left_mul_inr_right x, hr, map_one, mul_one]
  have hl : x.left = 1 := by
    rw [hxl] at h
    exact eq_one_of_isOfFinOrder _ (inl_injective.isOfFinOrder_iff.mp h)
  exact hx (by rw [hxl, hl, map_one])

example : {p : ℕ | p.Prime ∧
    ¬ ∃ H : Subgroup Klein, H.FiniteIndex ∧ IsResiduallyFiniteP p H}.Finite := by
  refine abelianByNilpotentVirtuallyResiduallyP_holds Klein fg torsionFree
    ⟨(rightHom : Klein →* C).ker, inferInstance, fun x hx y hy ↦ ?_, ?_⟩
  · rw [← range_inl_eq_ker_rightHom] at hx hy
    obtain ⟨m, rfl⟩ := hx
    obtain ⟨n, rfl⟩ := hy
    rw [← map_mul, ← map_mul, mul_comm]
  · exact Group.nilpotent_of_mulEquiv
      (QuotientGroup.quotientKerEquivOfSurjective (rightHom : Klein →* C) rightHom_surjective).symm

private theorem conj_a {n : ℕ} (hn : Odd n) : t ^ n * a * (t ^ n)⁻¹ = a⁻¹ := by
  have h2 : (MulEquiv.inv C : MulAut C) ^ 2 = 1 := by
    ext c
    simp [sq]
  obtain ⟨m, rfl⟩ := hn
  have hφ : inversion ((Multiplicative.ofAdd 1 : C) ^ (2 * m + 1)) = MulEquiv.inv C := by
    rw [map_pow, zpowersHom_apply, toAdd_ofAdd, zpow_one, pow_succ, pow_mul, h2, one_pow, one_mul]
  have h := inl_aut (φ := inversion) ((Multiplicative.ofAdd 1 : C) ^ (2 * m + 1))
    (Multiplicative.ofAdd 1)
  rw [hφ, map_pow, map_inv, map_pow] at h
  exact h.symm

example : ¬ IsResiduallyFiniteP 3 Klein := by
  intro h
  have ha : a ≠ 1 := fun ha ↦ by
    have : (Multiplicative.ofAdd 1 : C) = 1 := inl_injective ha
    exact absurd (congrArg Multiplicative.toAdd this) one_ne_zero
  obtain ⟨N, hN, ⟨k, hk⟩, haN⟩ := h a ha
  have hodd : Odd (3 ^ k) := Odd.pow (by decide)
  -- Conjugation by the element `t ^ 3 ^ k` of `N` inverts `a`, so `a ^ 2` lies in `N`.
  have ht : t ^ 3 ^ k ∈ N := hk ▸ N.pow_index_mem t
  have ha2 : a ^ 2 ∈ N := by
    have h1 : t ^ 3 ^ k * (a * (t ^ 3 ^ k)⁻¹ * a⁻¹) ∈ N :=
      mul_mem ht (hN.conj_mem _ (inv_mem ht) a)
    have h2 : t ^ 3 ^ k * (a * (t ^ 3 ^ k)⁻¹ * a⁻¹) = (a ^ 2)⁻¹ := by
      rw [← mul_assoc, ← mul_assoc, conj_a hodd, sq, mul_inv_rev]
    exact inv_mem_iff.mp (h2 ▸ h1)
  have ha3 : a ^ 3 ^ k ∈ N := hk ▸ N.pow_index_mem a
  obtain ⟨m, hm⟩ := hodd
  rw [hm, pow_succ, pow_mul] at ha3
  exact haN ((mul_mem_cancel_left (pow_mem ha2 m)).mp ha3)

end MathlibExtTest.GroupTheory.AbelianByNilpotentResiduallyPKourovka4Problem52
