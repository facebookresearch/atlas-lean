/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.SetTheory.Cardinal.LargeCardinal.WeakCompactness

open Cardinal MetaMathlibExt

-- The order property alone does not impose uncountability.
example : HasLinearOrderProperty 1 := by
  intro α _ hα
  obtain ⟨x⟩ := mk_ne_zero_iff.mp (hα.trans_ne one_ne_zero)
  have : Subsingleton (1 : Cardinal).ord.ToType := le_one_iff_subsingleton.mp (by simp)
  exact ⟨fun _ ↦ x, Or.inl fun i j hij ↦ (hij.ne (Subsingleton.elim i j)).elim⟩

-- The successor of ℵ₀ cannot be weakly compact.
example : ¬ IsWeaklyCompact ℵ₁ := by
  intro h
  have hlt := h.isInaccessible.isStrongLimit.isStrongPrelimit aleph0_lt_aleph_one
  exact hlt.not_ge (by rw [← succ_aleph0]; exact Order.succ_le_of_lt (cantor ℵ₀))

example (κ : Cardinal.{0}) (hκ : ℵ₀ < κ)
    (h : ∀ ρ : Cardinal.{0}, 1 < ρ → ρ < κ → PartitionRelation κ 2 ρ (fun _ ↦ κ)) :
    κ.IsInaccessible ∧ HasLinearOrderProperty κ := by
  have hw := isWeaklyCompact_of_forall_partitionRelation hκ h
  exact ⟨hw.isInaccessible, hw.hasLinearOrderProperty⟩
