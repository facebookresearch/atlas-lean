/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PlanarMatchingCutHardness
import CSLibExt.Complexity.NPComplete.PlanarMatchingCut.Geometry
import CSLibExt.Complexity.NPComplete.PlanarMatchingCut.Realisation
import CSLibExt.Complexity.NPComplete.PlanarMatchingCut.Emitter

/-!
# Tests for the strip construction

Check the two choices of a variable, a contradictory pair of clauses and the
empty-input convention. Exercise the graph and the emitter separately.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PlanarMatchingCut

open MatchingCut Strips Strips.Emit MetaMathlibExt.BitstringEncoding

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec planarMatchingCutDec :=
  satDec_polyManyOneRed_planarMatchingCut

example : emit [] = bitEncode (boardGraph 1 (program (lamp 1 [true]) 1)) := rfl

example : emit [true, false, true, true, false, true, false, false, true] =
    bitEncode (boardGraph 2 (program (lamp 1 [true, false, false, true]) 1)) :=
  emit_eq 2 1 _

example : canonical 3 [(2, 0), (0, 2), (0, 2), (1, 1), (3, 2)] = (3, [(0, 2)]) := by decide

example : WellFormed (boardGraph 2 (program (lamp 1 [true, false, false, true]) 1)) :=
  ⟨canonical_wf _ _, boardGraph_planar _ _⟩

example (b : Bool) : MatchingCutFeasible
    (boardGraph 1 (program (lamp 1 [b, !b]) 1)) := by
  rw [boardGraph_feasible (by decide), run_program]
  refine ⟨fun _ => b, fun i hi => ⟨0, by decide, ?_⟩⟩
  obtain rfl : i = 0 := by omega
  cases b <;> rfl

example : ¬ MatchingCutFeasible
    (boardGraph 2 (program (lamp 1 [true, false, false, true]) 1)) := by
  rw [boardGraph_feasible (by decide), run_program]
  rintro ⟨a, h⟩
  obtain ⟨j, hj, hp⟩ := h 0 (by decide)
  obtain ⟨k, hk, hn⟩ := h 1 (by decide)
  obtain rfl : j = 0 := by omega
  obtain rfl : k = 0 := by omega
  cases hv : a 0
  · rw [hv] at hp; contradiction
  · rw [hv] at hn; contradiction

end MetaMathlibExt.Complexity.NPComplete.PlanarMatchingCut
