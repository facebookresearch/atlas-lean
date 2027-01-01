/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultipleSequenceAlignmentSPScoreHardness

open Cslib.CookLevin
open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.MultipleSequenceAlignmentSPScore

-- The empty formula, an empty clause and a malformed bit string, with a single reduction.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    multipleSequenceAlignmentSPScoreDec (f (encodeCNF [])) = true ∧
    multipleSequenceAlignmentSPScoreDec (f (encodeCNF [[]])) = false ∧
    multipleSequenceAlignmentSPScoreDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_multipleSequenceAlignmentSPScore
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec, ite_eq_left]
    exact ⟨[], rfl, fun _ => false, by simp⟩
  · rw [← h, satDec, ite_eq_right]
    rintro ⟨φ, he, v, hv⟩
    obtain rfl := encodeCNF_injective he
    simpa using hv [] (by simp)
  · rw [← h, satDec, ite_eq_right]
    rintro ⟨φ, he, _⟩
    simp [encodeCNF] at he
