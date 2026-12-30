/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SimpleMaxCutStronglyChordalHardness
import CSLibExt.Complexity.NPComplete.IntervalGraphCompletionDefs
import Mathlib.Tactic.FinCases

/-!
# Tests for the reduction to SIMPLE MAX CUT for strongly chordal graphs

The reduction from SAT typechecks. Giving every vertex of the triangle the interval `[0, 0]`
shows that it is an interval graph, hence strongly chordal. With bound `2` the triangle is a
yes-instance, and a zero bound is rejected.
-/

namespace CSLibExtTest.Complexity.NPComplete.SimpleMaxCutStronglyChordalHardness

open MetaMathlibExt.BitstringEncoding (bitEncode)
open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutStronglyChordal
open MetaMathlibExt.Complexity.NPComplete.MaxCut (MaxCutInstance)

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec simpleMaxCutStronglyChordalDec :=
  satDec_polyManyOneRed_simpleMaxCutStronglyChordal

private theorem triangle_isIntervalGraph :
    IntervalGraphCompletion.IsIntervalGraph
      (Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (0, 2), (1, 2)]) := by
  refine ⟨fun _ => 0, fun _ => 0, fun _ => le_rfl, ?_⟩
  intro u v huv
  have h : (Set.Icc (0 : ℝ) 0 ∩ Set.Icc (0 : ℝ) 0).Nonempty :=
    ⟨0, ⟨le_rfl, le_rfl⟩, le_rfl, le_rfl⟩
  apply iff_of_true _ h
  fin_cases u <;> fin_cases v <;> first
    | exact (huv rfl).elim
    | simp [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]

-- The triangle is strongly chordal: it is an interval graph.
example : StronglyChordalSplitHamiltonianPath.IsStronglyChordal
    (Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (0, 2), (1, 2)]) :=
  isStronglyChordal_of_isIntervalGraph triangle_isIntervalGraph

-- The triangle has a cut with two edges.
example : simpleMaxCutStronglyChordalDec
    (bitEncode ((3, [(0, 1), (0, 2), (1, 2)], 2) : MaxCutInstance)) = true := by
  classical
  rw [simpleMaxCutStronglyChordalDec, MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode,
    decide_eq_true_eq]
  refine ⟨⟨?_, isStronglyChordal_of_isIntervalGraph triangle_isIntervalGraph, by decide⟩,
    {0}, ?_, [(0, 1), (0, 2)], by decide, by decide, ?_⟩
  · dsimp only [MaxCut.WellFormed]
    refine ⟨by decide, ?_⟩
    rintro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> decide
  · simp
  · intro e he
    simp at he
    rcases he with rfl | rfl <;> decide

-- A zero bound is rejected.
example : simpleMaxCutStronglyChordalDec
    (bitEncode ((3, [(0, 1), (0, 2), (1, 2)], 0) : MaxCutInstance)) = false := by
  simp [simpleMaxCutStronglyChordalDec, WellFormed]

end CSLibExtTest.Complexity.NPComplete.SimpleMaxCutStronglyChordalHardness
