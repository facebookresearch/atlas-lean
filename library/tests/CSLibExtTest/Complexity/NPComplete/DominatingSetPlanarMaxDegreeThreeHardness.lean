/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DominatingSetPlanarMaxDegreeThreeHardness
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.EmitSplit

/-! Tests for the split grid reduction, including the empty formula and an empty clause. -/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetPlanarMaxDegreeThree

open DominatingSetPartialGrid.PortSplit DominatingSet

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec
    dominatingSetPlanarMaxDegreeThreeDec := satDec_polyManyOneRed_dominatingSetPlanarMaxDegreeThree

-- The endpoints in an edge record need not be ordered by height.
example : split (3, [(0, 1), (1, 2)], 1) (fun v => v % 2) =
    (12, path 0 ++ path 1 ++ path 2 ++ [(3, 4), (4, 11)], 4) := by decide

example : output [] = (4, [(0, 1), (1, 2), (2, 3)], 2) := rfl

example : DominatingSetFeasible (output [true]) :=
  (output_spec _).2.2.2.mpr ⟨[], fun _ h => by cases h⟩

example : ¬DominatingSetFeasible (output [false, false]) := by
  intro h
  obtain ⟨a, ha⟩ := (output_spec _).2.2.2.mp h
  obtain ⟨j, b, hj, _⟩ := ha [] (List.mem_cons_self ..)
  simp at hj

end MetaMathlibExt.Complexity.NPComplete.DominatingSetPlanarMaxDegreeThree
