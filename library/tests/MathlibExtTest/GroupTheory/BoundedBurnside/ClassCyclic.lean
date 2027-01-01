/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.BoundedBurnside.ClassCyclic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

open MathlibExt.GroupTheory.BoundedBurnside

-- A class is cyclic and its generator has distinct integer powers in the ambient group.
example {Γ : Type*} [Group Γ] {n : ℕ} {L Δ τ : ℝ} {d : Γ → Γ → ℝ}
    (hs : Stage n L Δ τ d) (hc : Const n L Δ τ) {E : Subgroup Γ} (he : IsClass d n L E) :
    IsCyclic E ∧ Infinite E := by
  obtain ⟨x, hx, hi⟩ := hs.class_zpowers hc he
  refine ⟨E.isCyclic_iff_exists_zpowers_eq.mpr ⟨x, hx.symm⟩, ?_⟩
  have hm : x ∈ E := hx.symm ▸ Subgroup.mem_zpowers x
  exact Infinite.of_injective (fun k : ℤ => (⟨x ^ k, E.zpow_mem hm k⟩ : E))
    (fun _ _ h => injective_zpow_iff_not_isOfFinOrder.mpr hi (congrArg Subtype.val h))
