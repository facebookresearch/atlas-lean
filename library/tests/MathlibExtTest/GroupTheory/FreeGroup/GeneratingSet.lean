/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeGroup.GeneratingSet
import Mathlib.Analysis.Real.Cardinality
import Mathlib.GroupTheory.Rank

/-!
# Free generating sets inside the group, the rank, and an uncountable basis

The basis can be a subset of the group with its inclusion. For a finite basis the theorem computes
the rank of the group. For the basis of real numbers it excludes countable generating sets.
-/

open Cardinal

/- A free generating set is a subset whose inclusion is a free basis. -/
example {F : Type*} [Group F] {S T : Set F} (b : FreeGroupBasis S F) (_ : ∀ s : S, b s = s)
    (hT : Subgroup.closure T = ⊤) : #S ≤ #T := by
  simpa using b.lift_cardinalMk_le_of_closure_eq_top hT

example (n : ℕ) : Group.rank (FreeGroup (Fin n)) = n := by
  classical
  apply le_antisymm
  · refine (Group.rank_le (S := Finset.univ.image FreeGroup.of) ?_).trans
      (Finset.card_image_le.trans (by simp))
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, FreeGroup.closure_range_of]
  · obtain ⟨T, hT, h⟩ := Group.rank_spec (FreeGroup (Fin n))
    rw [← hT]
    simpa using (FreeGroupBasis.ofFreeGroup (Fin n)).lift_cardinalMk_le_of_closure_eq_top h

example {T : Set (FreeGroup ℝ)} (hT : Subgroup.closure T = ⊤) : ¬T.Countable := by
  intro h
  have h' : #ℝ ≤ #T := by
    simpa using (FreeGroupBasis.ofFreeGroup ℝ).lift_cardinalMk_le_of_closure_eq_top hT
  exact aleph0_lt_continuum.not_ge (mk_real ▸ h'.trans h.le_aleph0)
