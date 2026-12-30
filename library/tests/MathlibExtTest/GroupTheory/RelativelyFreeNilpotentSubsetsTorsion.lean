/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.RelativelyFreeNilpotentSubsetsTorsion

open MathlibExt.GroupTheory.RelativelyFreeNilpotentSubsetsTorsionKourovka8Problem56Wanted
open Subgroup

-- Class one on every subset gives the ordinary abelianization relations.
example (X : Type) : nilpotencyRelations (fun _ : Set X => 1) = _root_.commutator (FreeGroup X) := by
  apply le_antisymm
  · apply normalClosure_le_normal
    intro g hg
    obtain ⟨S, hS⟩ := Set.mem_iUnion.mp hg
    exact lowerCentralSeries_mono 1 (le_top : closure (FreeGroup.of '' S) ≤ ⊤) hS
  · intro g hg
    apply subset_normalClosure
    apply Set.mem_iUnion.mpr
    refine ⟨Set.univ, ?_⟩
    rw [Set.image_univ, FreeGroup.closure_range_of]
    exact hg

-- Check the quantifiers and positivity condition through the public quotient API.
example : ∃ (X : Type) (_ : Finite X) (f : Set X → ℕ), (∀ S, 0 < f S) ∧
    ∃ g : relativelyFreeGroup X f, g ≠ 1 ∧ IsOfFinOrder g := by
  by_contra h
  apply relativelyFreeGroupTorsionFree_refuted
  intro X hX f hf g hg hfin
  exact h ⟨X, hX, f, hf, g, hg, hfin⟩
