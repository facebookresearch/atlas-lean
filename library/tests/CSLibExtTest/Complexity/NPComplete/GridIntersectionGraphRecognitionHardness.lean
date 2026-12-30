/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.GridIntersectionGraphRecognitionHardness

/-!
# Tests for the reduction to grid intersection graph recognition
-/

open Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.GridIntersectionGraphRecognition

example : Cslib.Complexity.PolyManyOneRed satDec
    gridIntersectionGraphRecognitionDec := satDec_polyManyOneRed_gridIntersectionGraphRecognition

-- The same reduction accepts the empty conjunction, rejects a single empty clause,
-- and rejects the empty bit string, which lacks even the clause count.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    gridIntersectionGraphRecognitionDec (f (encodeCNF [])) = true ∧
    gridIntersectionGraphRecognitionDec (f (encodeCNF [[]])) = false ∧
    gridIntersectionGraphRecognitionDec (f []) = false := by
  obtain ⟨f, hf, correct⟩ := satDec_polyManyOneRed_gridIntersectionGraphRecognition
  refine ⟨f, hf, ?_⟩
  have yes : encodeCNF [] ∈ SATLang := ⟨[], rfl, fun _ => false, by simp⟩
  have no : encodeCNF [[]] ∉ SATLang := by
    rintro ⟨φ, he, v, hv⟩
    obtain rfl := encodeCNF_injective he
    simpa using hv [] (by simp)
  have malformed : [] ∉ SATLang := by
    rintro ⟨φ, he, _⟩
    simp [encodeCNF] at he
  rw [← correct, ← correct, ← correct]
  simp [satDec, yes, no, malformed]
