/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioningHardness
import CSLibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioningHardness.Dense
import CSLibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioningMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

namespace CSLibExtTest.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioningHardness

open Cslib.Complexity
open MetaMathlibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioning

-- The reduction and the separate verifier refer to the same encoded language.
example : NPComplete minimumEdgeLengthRectangularPartitioningDec :=
  NPComplete.mk minimumEdgeLengthRectangularPartitioning_mem_NP
    (NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_minimumEdgeLengthRectangularPartitioning)

-- A dangling bit does not complete a clause. A completed empty clause makes the input false.
example : minimumEdgeLengthRectangularPartitioningDec (Reduction.emit [true]) = true := by
  classical
  rw [← Reduction.emit_correct, DenseSAT.denseSatDec, decide_eq_true_eq]
  exact ⟨[], by simp [DenseSAT.cnfSat, DenseSAT.decodeCNF, DenseSAT.decodeAux]⟩

example : minimumEdgeLengthRectangularPartitioningDec (Reduction.emit [false, false]) = false := by
  classical
  rw [← Reduction.emit_correct, DenseSAT.denseSatDec, decide_eq_false_iff_not]
  simp [DenseSAT.SAT, DenseSAT.cnfSat, DenseSAT.clauseSat, DenseSAT.decodeCNF, DenseSAT.decodeAux]

-- A positive literal can spend both rails, whereas an absent literal cannot.
example : (Grid.slot (some true)).Admits ⟨Grid.rails true, Grid.strands true, 0,
    Grid.strands true⟩ := (Grid.slot_iff _ _ _ _ _).mpr ⟨rfl, .inr ⟨rfl, rfl, rfl⟩⟩

example (t : Bool) : ¬(Grid.slot none).Admits ⟨Grid.rails true, Grid.strands t, 0,
    Grid.strands t⟩ := by
  rw [Grid.slot_iff]
  decide +revert

-- The repaired diagonal adds the western pixel, not the whole missing block.
example : Dilation.Pixel {(0, 0), (1, 1)} 8 (7, 8) ∧
    ¬Dilation.Pixel {(0, 0), (1, 1)} 8 (6, 8) := by
  unfold Dilation.Pixel Dilation.Solid Dilation.coarse
  decide +kernel

end CSLibExtTest.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioningHardness
