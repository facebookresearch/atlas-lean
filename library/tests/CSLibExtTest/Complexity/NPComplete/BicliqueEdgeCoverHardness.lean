/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.BicliqueEdgeCoverHardness
import CSLibExt.Computability.Complexity.DenseToBinary
import CSLibExt.Computability.Complexity.Karp.ColorCorrect

/-!
# Tests for the reduction to BICLIQUE EDGE COVER
-/

namespace CSLibExtTest.Complexity.NPComplete.BicliqueEdgeCoverHardness

open MetaMathlibExt.Complexity.NPComplete.BicliqueEdgeCover
open Cslib.CookLevin Cslib.Complexity.Karp Cslib.Complexity.DenseSAT.ToBinary

-- The listed direction is forbidden, the reverse allowed. Repetitions change nothing.
example : target 2 [(0, 1), (0, 1)] =
    (4, 4, [(0, 0), (0, 2), (2, 2), (1, 0), (3, 0), (1, 1), (1, 3), (3, 3)], 5) := by
  decide

-- With no vertices the empty cover suffices.
example : BicliqueEdgeCoverFeasible (target 0 []) :=
  ⟨[], by decide, by simp, by simp [target, edges]⟩

-- The four-clique used by the SAT reduction for malformed inputs needs more than three colors.
example : bicliqueEdgeCoverDec (reduce noCol) = false := by
  rw [← col3Dec_noCol]
  exact (reduce_correct (n := 4)
    (es := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]) (by decide)).symm

-- A single polynomial-time map distinguishes the empty conjunction, the empty clause and
-- an undecodable SAT input.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    bicliqueEdgeCoverDec (f (encodeCNF [])) = true ∧
    bicliqueEdgeCoverDec (f (encodeCNF [[]])) = false ∧ bicliqueEdgeCoverDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_bicliqueEdgeCover
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    simp [CNFSat]
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

end CSLibExtTest.Complexity.NPComplete.BicliqueEdgeCoverHardness
