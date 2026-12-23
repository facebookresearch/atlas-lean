/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.DominatingSetGridGraphsHardness

/-! Tests for the induced grid reduction. -/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetGridGraphs

open GridGraphHamiltonianCircuit (gridEdges)

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec dominatingSetGridGraphsDec :=
  satDec_polyManyOneRed_dominatingSetGridGraphs

-- The empty dense formula and a dangling bit both give a single isolated vertex.
example : transform [] = transform [true] ∧ (transform []).1.length = 1 ∧
    (transform []).2 = 1 := by decide

-- In contrast, the terminated empty clause is a no-instance.
open Cslib.Complexity.DenseSAT MetaMathlibExt.BitstringEncoding in
example : dominatingSetGridGraphsDec (bitEncode (transform [false, false])) = false := by
  rw [← transform_correct]
  simp [denseSatDec, SAT, decodeCNF, decodeAux, cnfSat, clauseSat]

-- The first two variable-gadget sites are adjacent before scaling. Omitting their
-- edge leaves a gap, while including it gives exactly the four edges of a path.
example : gridEdges (subdivide 1 (2, [], 1)).1 = [] := by decide

example : gridEdges (subdivide 1 (2, [(0, 1)], 1)).1 = [(0, 2), (1, 4), (2, 3), (3, 4)] ∧
    (subdivide 1 (2, [(0, 1)], 1)).2 = 2 := by decide

end MetaMathlibExt.Complexity.NPComplete.DominatingSetGridGraphs
