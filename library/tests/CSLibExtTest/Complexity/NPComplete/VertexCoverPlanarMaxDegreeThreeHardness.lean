/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.VertexCoverPlanarMaxDegreeThreeHardness

namespace MetaMathlibExt.Complexity.NPComplete.VertexCoverPlanarMaxDegreeThree

example : Cslib.Complexity.PolyManyOneRed
    Cslib.Complexity.Karp.vertexCoverDec vertexCoverPlanarMaxDegreeThreeDec :=
  vertexCoverDec_polyManyOneRed_vertexCoverPlanarMaxDegreeThree

-- The empty formula bypasses the grid. An empty clause, in contrast, cannot pass a true bit.
example : emit [] = (1, [], 1) := rfl

example : ¬VertexCoverPlanarMaxDegreeThreeFeasible (grid 1 1 [false, false]) := by
  intro h
  obtain ⟨x, hx⟩ := rows_of_full (by decide) ((full_iff (by decide) _).mp h)
  obtain ⟨j, hj, h'⟩ := hx 0 (by decide)
  have : j = 0 := by omega
  subst j
  cases hx' : x 0 <;> rw [hx'] at h' <;> contradiction

-- A negative literal may activate the row at the first cell.
example : VertexCoverPlanarMaxDegreeThreeFeasible (grid 1 1 [false, true]) := by
  apply (full_iff (by decide) _).mpr
  apply full_of_rows (by decide)
  refine ⟨fun _ => false, fun i hi => ⟨0, by decide, ?_⟩⟩
  have : i = 0 := by omega
  subst i
  rfl

end MetaMathlibExt.Complexity.NPComplete.VertexCoverPlanarMaxDegreeThree
