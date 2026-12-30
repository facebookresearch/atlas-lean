/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.OneInThreeSatHardness
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness

/-! # Tests for the 3SAT to 1-IN-3-SAT reduction -/

namespace CSLibExtTest.Complexity.NPComplete.OneInThreeSatHardness

open Cslib.Complexity.Karp MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.OneInThreeSat

example : Cslib.Complexity.PolyManyOneRed sat3Dec oneInThreeSatDec :=
  sat3Dec_polyManyOneRed_oneInThreeSat

-- Isolated vertices introduce no constraints.
example : translate (4, [], 3) = (12, []) := rfl

-- The vertices of a path share the middle row, but the edges get distinct fresh rows.
example : translate (3, [(0, 1), (1, 2)], 3) = (15, block 0 1 3 ++ block 1 2 4) := rfl

-- Colors 0 and 1 at the endpoints leave color 2 for the edge.
example : OneInThreeSatFeasible (translate (2, [(0, 1)], 3)) := by
  refine ⟨[true, false, false, false, true, false, false, false, true], rfl, ?_⟩
  unfold Cslib.Logic.LegacyPL.CNFLiteral.Satisfies
  decide

-- The fallback graph for malformed SAT inputs is the complete graph on four vertices.
example : ¬ OneInThreeSatFeasible (translate (4, [(0, 1), (0, 2), (0, 3), (1, 2),
    (1, 3), (2, 3)], 3)) := by
  rw [feasible_translate _ (by unfold GraphColoring.WellFormed; decide)]
  intro hc
  have h : col3Dec noCol = true := col3Dec_encodeE_eq_true.mpr ⟨by decide, hc⟩
  simp [col3Dec_noCol] at h

end CSLibExtTest.Complexity.NPComplete.OneInThreeSatHardness
