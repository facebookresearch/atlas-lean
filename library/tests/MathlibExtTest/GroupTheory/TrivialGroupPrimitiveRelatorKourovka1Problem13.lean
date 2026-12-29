/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.TrivialGroupPrimitiveRelatorKourovka1Problem13

open MathlibExt.GroupTheory.TrivialGroupPrimitiveRelatorKourovka1Problem13Wanted

/-! The standard one-letter presentation admits a primitive replacement. The refutation
requires a counterexample, not failure for every presentation. -/

example : ∃ w : FreeGroup (Fin 1), IsPrimitive w ∧
    PresentsTrivialGroup (Function.update FreeGroup.of 0 w) := by
  refine ⟨FreeGroup.of 0, ⟨FreeGroupBasis.ofRepr (MulEquiv.refl _), 0, rfl⟩, ?_⟩
  rw [Function.update_eq_self]
  exact QuotientGroup.subsingleton_iff.mpr (top_unique
    ((FreeGroup.closure_range_of (Fin 1)).symm.le.trans Subgroup.closure_le_normalClosure))

example : ∃ (n m : ℕ) (r : Fin m → FreeGroup (Fin n)), 1 ≤ n ∧ PresentsTrivialGroup r ∧
    ∀ i w, IsPrimitive w → ¬ PresentsTrivialGroup (Function.update r i w) := by
  by_contra! h
  apply trivialPresentationPrimitiveReplacement_refuted
  exact h
