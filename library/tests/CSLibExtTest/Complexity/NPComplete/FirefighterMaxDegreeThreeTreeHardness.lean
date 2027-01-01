/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.FirefighterMaxDegreeThreeTreeHardness

/-! # SAT instances and their images under the FIREFIGHTER reduction -/

namespace CSLibExtTest.Complexity.NPComplete.FirefighterMaxDegreeThreeTreeHardness

open Cslib.CookLevin MetaMathlibExt.Complexity.NPComplete.FirefighterMaxDegreeThreeTree

-- One and the same map handles empty conjunctions, empty clauses, and malformed input.
example : ∃ f : List Bool → List Bool,
    firefighterMaxDegreeThreeTreeDec (f (encodeCNF [])) = true ∧
    firefighterMaxDegreeThreeTreeDec (f (encodeCNF [[]])) = false ∧
    firefighterMaxDegreeThreeTreeDec (f []) = false := by
  obtain ⟨f, _, h⟩ := satDec_polyManyOneRed_firefighterMaxDegreeThreeTree
  refine ⟨f, ?_, ?_, ?_⟩
  · rw [← h]
    have he : encodeCNF [] ∈ SATLang := ⟨[], rfl, fun _ => false, by simp⟩
    simp [satDec, he]
  · rw [← h]
    have he : encodeCNF [[]] ∉ SATLang := by
      rintro ⟨φ, hφ, a, ha⟩
      obtain rfl := encodeCNF_injective hφ
      simpa using ha [] (by simp)
    simp [satDec, he]
  · rw [← h]
    have he : [] ∉ SATLang := by
      rintro ⟨φ, hφ, _⟩
      simp [encodeCNF] at hφ
    simp [satDec, he]

end CSLibExtTest.Complexity.NPComplete.FirefighterMaxDegreeThreeTreeHardness
