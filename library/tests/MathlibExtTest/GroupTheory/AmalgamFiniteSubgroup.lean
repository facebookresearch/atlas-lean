/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.AmalgamFiniteSubgroup
import Mathlib.Data.ZMod.QuotientGroup

/-!
# Conjugates of the factors, cyclic subgroups, and torsion-free factors
-/

open Monoid

variable {D : Type*} [Group D] {G : Bool → Type*} [∀ i, Group (G i)] {φ : ∀ i, D →* G i}
  (hφ : ∀ i, Function.Injective (φ i))

include hφ

example (H : Subgroup (PushoutI φ)) [Finite H] :
    ∃ i, ∃ g : PushoutI φ, H ≤ (PushoutI.of (φ := φ) i).range.map (MulAut.conj g).toMonoidHom := by
  obtain ⟨i, g, h⟩ := PushoutI.exists_conj_mem_range_of_finite hφ H
  exact ⟨i, g, fun x hx => ⟨_, h x hx, by simp [mul_assoc]⟩⟩

example (g : PushoutI φ) (hg : IsOfFinOrder g) :
    ∃ i, ∃ x : G i, IsConj (PushoutI.of (φ := φ) i x) g := by
  have : Finite (Subgroup.zpowers g) := hg.finite_zpowers
  obtain ⟨i, x, h⟩ := PushoutI.exists_conj_mem_range_of_finite hφ (Subgroup.zpowers g)
  obtain ⟨y, hy⟩ := h g (Subgroup.mem_zpowers g)
  exact ⟨i, y, isConj_iff.mpr ⟨x, by rw [hy]; simp [mul_assoc]⟩⟩

example (hG : ∀ i, ∀ x : G i, IsOfFinOrder x → x = 1) (H : Subgroup (PushoutI φ)) [Finite H] :
    H = ⊥ := by
  obtain ⟨i, g, h⟩ := PushoutI.exists_conj_mem_range_of_finite hφ H
  refine H.eq_bot_iff_forall.mpr fun x hx => ?_
  obtain ⟨y, hy⟩ := h x hx
  have hxy : IsConj x (PushoutI.of (φ := φ) i y) := isConj_iff.mpr ⟨g⁻¹, by rw [hy, inv_inv]⟩
  have hy := (PushoutI.of_injective hφ i).isOfFinOrder_iff.mp
    (hxy.isOfFinOrder (H.subtype.isOfFinOrder (isOfFinOrder_of_finite (⟨x, hx⟩ : H))))
  rwa [hG i y hy, map_one, isConj_one_left] at hxy
