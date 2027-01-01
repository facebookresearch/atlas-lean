/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeGroup.SchreierTransversal
import Mathlib.GroupTheory.FreeGroup.Reduce

/-! # Tests for Schreier transversals in free groups -/

open scoped Pointwise

namespace MathlibExtTest.GroupTheory.FreeGroup.SchreierTransversal

variable {ι F : Type*} [Group F]

-- The whole group is one right coset, and the empty word alone is a Schreier transversal for it.
example (b : FreeGroupBasis ι F) : b.IsSchreierTransversal ⊤ {[]} where
  isReduced w hw := by
    rw [Set.mem_singleton_iff.1 hw]
    exact FreeGroup.IsReduced.nil
  existsUnique_mem_rightCoset g :=
    ⟨[], ⟨rfl, by simp⟩, fun w hw ↦ hw.1⟩
  prefix_mem w hw u hu := by
    rw [Set.mem_singleton_iff.1 hw, List.prefix_nil] at hu
    exact hu

-- Every Schreier transversal contains the empty word.
example (b : FreeGroupBasis ι F) (H : Subgroup F) (T : Set (List (ι × Bool)))
    (h : b.IsSchreierTransversal H T) : [] ∈ T := by
  obtain ⟨w, ⟨hw, -⟩, -⟩ := h.existsUnique_mem_rightCoset 1
  exact h.prefix_mem w hw [] List.nil_prefix

-- A set with a word that is not reduced is not a Schreier transversal.
example (b : FreeGroupBasis ι F) (H : Subgroup F) (i : ι) :
    ¬ b.IsSchreierTransversal H {[], [(i, true), (i, false)]} := fun h ↦ by
  have := h.isReduced [(i, true), (i, false)] (by simp)
  simp [FreeGroup.isReduced_cons_cons] at this

-- For the trivial subgroup, the right cosets are the elements, and the set of all reduced words
-- is a Schreier transversal.
example [DecidableEq ι] (b : FreeGroupBasis ι F) :
    b.IsSchreierTransversal ⊥ {w | FreeGroup.IsReduced w} where
  isReduced _ hw := hw
  existsUnique_mem_rightCoset g := by
    refine ⟨(b.repr g).toWord, ⟨FreeGroup.isReduced_toWord, ?_⟩, fun w ⟨hw, hg⟩ ↦ ?_⟩
    · simp [FreeGroup.mk_toWord]
    · rw [mem_rightCoset_iff, SetLike.mem_coe, Subgroup.mem_bot, mul_inv_eq_one,
        MulEquiv.symm_apply_eq] at hg
      rw [← hg, FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq hw]
  prefix_mem _ hw _ hu := FreeGroup.IsReduced.infix hw hu.isInfix

end MathlibExtTest.GroupTheory.FreeGroup.SchreierTransversal
