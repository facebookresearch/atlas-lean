/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.GeneralizedAssignmentSatDecPolyManyOneRedGeneralizedAssignment

/-!
# Tests for the reduction from SAT to GENERALIZED ASSIGNMENT
-/

open MetaMathlibExt.Complexity.NPComplete.GeneralizedAssignment
open Cslib.CookLevin

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    (∀ φ : CNF, generalizedAssignmentDec (f (encodeCNF φ)) = true ↔ CNFSat φ) ∧
    (∀ x, (∀ φ, encodeCNF φ ≠ x) → generalizedAssignmentDec (f x) = false) := by
  obtain ⟨f, hp, h⟩ := satDec_polyManyOneRed_generalizedAssignment
  refine ⟨f, hp, fun φ => ?_, fun x hx => ?_⟩
  · rw [← h]
    unfold satDec
    split
    · rename_i hm
      obtain ⟨ψ, he, hs⟩ : IsSATEncoded (encodeCNF φ) := hm
      exact iff_of_true rfl (encodeCNF_injective he ▸ hs)
    · rename_i hm
      exact iff_of_false Bool.false_ne_true (fun hs => hm ⟨φ, rfl, hs⟩)
  · rw [← h]
    simp [satDec, SATLang, IsSATEncoded, hx]
