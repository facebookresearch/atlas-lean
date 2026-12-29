/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.PrimitiveReplacement.Relators

open Subgroup

/-! The designated relator must survive every surjection onto its target. -/

example {ι : Type*} [Finite ι] (A : ι → Type*)
    [∀ i, Group (A i)] [∀ i, IsSimpleGroup (A i)] [∀ i, Finite (A i)]
    (hnc : ∀ i, ¬ IsMulCommutative (A i)) (hcard : Function.Injective fun i ↦ Nat.card (A i)) :
    ∃ r : ι → FreeGroup ι, ∀ i (f : FreeGroup ι →* A i), Function.Surjective f → f (r i) ≠ 1 := by
  obtain ⟨r, hr, h⟩ := FreeGroup.exists_normalGenerators_for_simple_quotients A hnc hcard
  refine ⟨r, ?_⟩
  intro i f hf hi
  have hle : normalClosure (Set.range r) ≤ f.ker := by
    apply normalClosure_le_normal
    refine Set.range_subset_iff.mpr fun k ↦ MonoidHom.mem_ker.mpr ?_
    by_cases hk : k = i
    · exact hk ▸ hi
    · exact h i f hf k hk
  rw [hr] at hle
  obtain ⟨y, hy⟩ := exists_ne (1 : A i)
  obtain ⟨x, rfl⟩ := hf y
  exact hy (MonoidHom.mem_ker.mp (hle (mem_top x)))
