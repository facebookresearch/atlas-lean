/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.FeedbackVertexSetDirectedPlanarDegreeThreeHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# SAT reduces to FEEDBACK VERTEX SET on planar digraphs with in- and out-degree at most 3: tests
-/

namespace CSLibExtTest.Complexity.NPComplete.FeedbackVertexSetDirectedPlanarDegreeThreeHardness

open MetaMathlibExt.Complexity.NPComplete FeedbackVertexSetDirectedPlanarDegreeThree
open Cslib.Complexity

-- The dense encoding `1000` of the clause `x₀` is padded to two variables: four columns and two rows
-- of tiles with 12 cells each, and the bound `4 * 4 + 4`. The clause has `x₀` but not its negation.
example : (reduce [true, false, false, false]).1 = 96 ∧
    (reduce [true, false, false, false]).2.2 = 20 ∧ clauses [true, false, false, false] = 1 ∧
    bit [true, false, false, false] 0 0 = true ∧ bit [true, false, false, false] 0 1 = false := by
  decide +kernel

-- A formula without clauses maps to a fixed yes-instance.
example : reduce [] = (1, [], 1) := by decide +kernel
example : reduce [true, false] = (1, [], 1) := by decide +kernel

-- SAT reduces to the problem, so it is NP-hard.
example : NPHard feedbackVertexSetDirectedPlanarDegreeThreeDec :=
  NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_feedbackVertexSetDirectedPlanarDegreeThree

end CSLibExtTest.Complexity.NPComplete.FeedbackVertexSetDirectedPlanarDegreeThreeHardness
