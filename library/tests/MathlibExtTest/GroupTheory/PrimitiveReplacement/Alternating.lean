/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.PrimitiveReplacement.Alternating
import Mathlib.GroupTheory.FreeGroup.Basic

/-! The smallest allowed degree gives a quotient of the free group of rank two. -/

example : ∃ f : FreeGroup (Fin 2) →* alternatingGroup (Fin 5), Function.Surjective f := by
  obtain ⟨a, b, hab⟩ := alternatingGroup.exists_pair_generating_fin (n := 2) le_rfl
  refine ⟨FreeGroup.lift ![a, b], FreeGroup.lift_surjective_iff_closure_range_eq_top.mpr ?_⟩
  rw [eq_top_iff, ← hab]
  exact Subgroup.closure_mono (Set.pair_subset_iff.mpr ⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩)
