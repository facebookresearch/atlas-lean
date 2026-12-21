/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ExactWeightCodewordHardness
import CSLibExt.Computability.Complexity.Karp.ColorCorrect

namespace MetaMathlibExt.Complexity.NPComplete.ExactWeightCodeword

open Cslib.Complexity.Karp BitstringEncoding

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec exactWeightCodewordDec :=
  satDec_polyManyOneRed_exactWeightCodeword

-- The spare triple is the entire instance when there are no vertices.
example : graphTable (groups 0 []) =
    (List.replicate 3 [true, false, false, false], List.replicate 4 false, 2) := by decide

example : exactWeightCodewordDec (emitTable (prepare none (encodeE 0 []))) = true := by
  rw [prepare_graph, emit_frames]
  simp only [exactWeightCodewordDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨graph_wellFormed _ _, (graph_feasible (n := 0) (es := []) (by simp)).mpr
    ⟨fun _ => 0, by simp [ColProper]⟩⟩

-- Vertex zero has an empty unary code; its edge still needs a nonempty frame.
example : prepare none (encodeE 2 [(0, 1)]) =
    [false, false, false, true, false, true, true, false] := by decide

-- The complete graph on four vertices is the no-instance used for malformed SAT inputs.
example : ¬ ExactWeightCodewordFeasible
    (graphTable (groups 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)])) := by
  intro h
  apply not_colorable_noCol
  have hb : ∀ e ∈ ([(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] : List (ℕ × ℕ)),
      e.1 < 4 ∧ e.2 < 4 ∧ e.1 ≠ e.2 := by decide
  exact (colorable_iff_exists_colProper hb).mpr ((graph_feasible hb).mp h)

end MetaMathlibExt.Complexity.NPComplete.ExactWeightCodeword
