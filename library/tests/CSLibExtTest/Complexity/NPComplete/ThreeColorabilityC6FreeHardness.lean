/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ThreeColorabilityC6FreeHardness

/-!
# Tests for the reduction from SAT to 3-COLORABILITY OF C6-FREE GRAPHS

Check both decisions on graphs with replaced edges, an undecodable input, and why an edge must
not be listed twice.
-/

namespace CSLibExtTest.Complexity.NPComplete.ThreeColorabilityC6FreeHardness

open Cslib.Complexity.Karp MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityC6Free
open MetaMathlibExt.Complexity.NPComplete.GraphColoring (Graph)
open MetaMathlibExt.Complexity.NPComplete.GraphColoring.Hardness

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec threeColorabilityC6FreeDec :=
  satDec_polyManyOneRed_threeColorabilityC6Free

-- A triangle has a 3-coloring, and so has the graph with its edges replaced.
example : threeColorabilityC6FreeDec (bitEncode (target 3 [(0, 1), (1, 2), (2, 0)])) = true := by
  rw [dec_target (by unfold GraphColoring.WellFormed; decide)]
  exact (edgeGraph 3 _).colorable_of_fintype.mono (by simp)

-- The complete graph on four vertices has no 3-coloring.
example : threeColorabilityC6FreeDec
    (bitEncode (target 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)])) = false := by
  rw [Bool.eq_false_iff, ne_eq, dec_target (by unfold GraphColoring.WellFormed; decide)]
  exact not_colorable_noCol

-- An edge listed in both directions is replaced twice, which gives the induced six-cycle
-- `0 - 2 - 4 - 1 - 5 - 7 - 0`. So the decision problem rejects, although the graph is 3-colorable.
example : (Graph (target 2 [(0, 1), (1, 0)])).Colorable 3 ∧
    threeColorabilityC6FreeDec (bitEncode (target 2 [(0, 1), (1, 0)])) = false := by
  have hc : (SimpleGraph.cycleGraph 6).IsIndContained (Graph (target 2 [(0, 1), (1, 0)])) := by
    let f : Fin 6 ↪ Fin 8 := ⟨![0, 2, 4, 1, 5, 7], by decide⟩
    refine ⟨⟨f, fun {a b} => ?_⟩⟩
    simp only [Graph, edgeGraph, SimpleGraph.fromRel_adj]
    fin_cases a <;> fin_cases b <;> decide
  constructor
  · rw [colorable_target_iff (by decide)]
    exact (edgeGraph 2 _).colorable_of_fintype.mono (by simp)
  · simp only [threeColorabilityC6FreeDec, bitDecode_bitEncode, decide_eq_false_iff_not]
    exact fun h => h.1.2.2 hc

-- The reduction sends a string that encodes no formula to a no-instance.
example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    threeColorabilityC6FreeDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_threeColorabilityC6Free
  refine ⟨f, hf, ?_⟩
  rw [← h, satDec_eq_col3Dec_reduceCol]
  exact col3Dec_noCol

end CSLibExtTest.Complexity.NPComplete.ThreeColorabilityC6FreeHardness
