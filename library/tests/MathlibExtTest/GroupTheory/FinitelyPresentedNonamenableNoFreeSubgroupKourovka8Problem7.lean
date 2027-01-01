/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FinitelyPresentedNonamenableNoFreeSubgroupKourovka8Problem7

/-! # Tests for the finitely presented non-amenable group without free subgroups of rank two -/

namespace MathlibExtTest.GroupTheory.FinitelyPresentedNonamenableNoFreeSubgroupKourovka8Problem7

open MathlibExt.GroupTheory
open MathlibExt.GroupTheory.FinitelyPresentedNonamenableNoFreeSubgroupKourovka8Problem7Wanted
open scoped Pointwise symmDiff

open Classical in
-- The statement with the Følner condition written out.
example : ∃ (G : Type) (_ : Group G), Group.IsFinitelyPresented G ∧
    (∃ K : Finset G, ∃ ε : ℝ, 0 < ε ∧ ∀ F : Finset G, F.Nonempty →
      ∃ s ∈ K, ε ≤ (((s • F) ∆ F).card : ℝ) / F.card) ∧
    ∀ f : FreeGroup (Fin 2) →* G, ¬ Function.Injective f := by
  obtain ⟨G, _, hfp, hna, hfree⟩ := finitelyPresentedNonamenableNoFreeSubgroup_holds
  refine ⟨G, inferInstance, hfp, ?_, hfree⟩
  simpa only [IsAmenable, not_forall, not_exists, not_and, not_lt, exists_prop] using hna

-- So a non-amenable group need not have a free subgroup of rank two, even if it is finitely
-- presented.
example : ¬ ∀ (G : Type) [Group G], Group.IsFinitelyPresented G → ¬ IsAmenable G →
    ∃ f : FreeGroup (Fin 2) →* G, Function.Injective f := by
  intro h
  obtain ⟨G, _, hfp, hna, hfree⟩ := finitelyPresentedNonamenableNoFreeSubgroup_holds
  obtain ⟨f, hf⟩ := h G hfp hna
  exact hfree f hf

end MathlibExtTest.GroupTheory.FinitelyPresentedNonamenableNoFreeSubgroupKourovka8Problem7
