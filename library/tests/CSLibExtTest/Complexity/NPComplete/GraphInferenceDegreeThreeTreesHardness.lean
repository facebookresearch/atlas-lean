/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.GraphInferenceDegreeThreeTreesHardness

/-!
# Tests for SAT reduction to graph inference on subcubic trees
-/

namespace CSLibExtTest.Complexity.NPComplete.GraphInferenceDegreeThreeTreesHardness

open Cslib.CookLevin MetaMathlibExt.Complexity.NPComplete.GraphInferenceDegreeThreeTrees

-- One reduction must preserve both the empty conjunction and the empty clause, and reject
-- a truncated encoding as well.
example : ∃ r : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime r ∧
    graphInferenceDegreeThreeTreesDec (r (encodeCNF [])) = true ∧
    graphInferenceDegreeThreeTreesDec (r (encodeCNF [[]])) = false ∧
    graphInferenceDegreeThreeTreesDec (r []) = false := by
  obtain ⟨r, hr, h⟩ := satDec_polyManyOneRed_graphInferenceDegreeThreeTrees
  refine ⟨r, hr, ?_, ?_, ?_⟩ <;> rw [← h]
  · apply ite_eq_left
    exact ⟨[], rfl, fun _ => false, by simp⟩
  · apply ite_eq_right
    rintro ⟨φ, he, _, hv⟩
    obtain rfl := encodeCNF_injective he
    simpa using hv [] (by simp)
  · apply ite_eq_right
    rintro ⟨φ, he, -⟩
    have hdec := decodeCNF_encodeCNF φ
    rw [he] at hdec
    change (none : Option CNF) = some φ at hdec
    cases hdec

end CSLibExtTest.Complexity.NPComplete.GraphInferenceDegreeThreeTreesHardness
