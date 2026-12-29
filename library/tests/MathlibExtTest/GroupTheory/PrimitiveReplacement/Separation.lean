/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.PrimitiveReplacement.Separation

open Subgroup

/-! A prescribed value has a simultaneous lift in two normal subgroups. -/

example {G S : Type*} [Group G] [Group S] [IsSimpleGroup S] (hnc : ¬ IsMulCommutative S)
    {f : G →* S} (hf : Function.Surjective f) {N M : Subgroup G} [N.Normal] [M.Normal]
    (hN : ¬ N ≤ f.ker) (hM : ¬ M ≤ f.ker) (y : S) :
    ∃ x ∈ N, x ∈ M ∧ f x = y := by
  have h := map_sInf_eq_top_of_isSimpleGroup hf hnc (Set.finite_singleton M |>.insert N) (by
    rintro L (rfl | h)
    · exact ⟨inferInstance, hN⟩
    · obtain rfl := Set.mem_singleton_iff.mp h
      exact ⟨inferInstance, hM⟩)
  rw [sInf_insert, sInf_singleton] at h
  obtain ⟨x, hx, hxy⟩ := mem_map.mp (show y ∈ (N ⊓ M).map f by rw [h]; exact mem_top _)
  exact ⟨x, hx.1, hx.2, hxy⟩
