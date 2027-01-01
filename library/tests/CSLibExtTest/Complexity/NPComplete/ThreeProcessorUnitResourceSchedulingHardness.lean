/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ThreeProcessorUnitResourceSchedulingHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.Hardness

/-! # Tests for SAT reducing to scheduling with three processors and unit resources -/

namespace CSLibExtTest.Complexity.NPComplete.ThreeProcessorUnitResourceSchedulingHardness

open MetaMathlibExt.BitstringEncoding Cslib.Complexity.Karp
open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.ThreeProcessorUnitResourceScheduling

-- With the NP-hardness of SAT, the reduction shows that the scheduling problem is NP-hard.
example : Cslib.Complexity.NPHard threeProcessorUnitResourceSchedulingDec :=
  .of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_threeProcessorUnitResourceScheduling

-- The first two clauses have a common literal. The third has none with either of them, so it shares
-- a unit resource with each: the pairs (0, 2), (1, 2), (2, 0) and (2, 1) of the nine pairs.
example : ofClauses [[(0, true), (1, true)], [(1, true), (2, false)], [(1, false), (2, true)]] 2 =
    (3, 9, [1, 1, 1, 1, 1, 1, 1, 1, 1],
      [[0, 0, 1, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 1, 0, 1, 0], [0, 0, 1, 0, 0, 1, 1, 1, 0]],
      2) := by decide

private theorem dec_iff_colorable {n : ℕ} {es : List (ℕ × ℕ)}
    (h : GraphColoring.WellFormed (n, es, 3)) :
    threeProcessorUnitResourceSchedulingDec (bitEncode (fromGraph (n, es, 3))) = true ↔
      (edgeGraph n es).Colorable 3 := by
  rw [dec_fromGraph h rfl, GraphColoring.graphColoringDec, bitDecode_bitEncode]
  simp only [decide_eq_true_eq]
  exact and_iff_right h

-- Accepted: the graph without vertices, and a triangle among 2 ^ 100 vertices, which the reduction
-- does not go through one by one.
example : threeProcessorUnitResourceSchedulingDec (bitEncode (fromGraph (0, [], 3))) = true :=
  (dec_iff_colorable (by simp [GraphColoring.WellFormed])).mpr (.of_isEmpty 3)

example : threeProcessorUnitResourceSchedulingDec
    (bitEncode (fromGraph (2 ^ 100, [(0, 1), (0, 2), (1, 2)], 3))) = true := by
  rw [dec_iff_colorable (by unfold GraphColoring.WellFormed; decide),
    colorable_iff_exists_colProper (by decide)]
  exact ⟨fun i => Fin.ofNat 3 i, by unfold ColProper; decide⟩

-- Rejected: the complete graph on four vertices.
example : threeProcessorUnitResourceSchedulingDec (bitEncode
    (fromGraph (4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], 3))) = false := by
  rw [Bool.eq_false_iff, ne_eq, dec_iff_colorable (by unfold GraphColoring.WellFormed; decide)]
  exact not_colorable_noCol

end CSLibExtTest.Complexity.NPComplete.ThreeProcessorUnitResourceSchedulingHardness
