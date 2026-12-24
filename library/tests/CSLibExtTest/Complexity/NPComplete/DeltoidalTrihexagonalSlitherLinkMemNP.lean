/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DeltoidalTrihexagonalSlitherLinkMemNP

/-!
# Tests for deltoidal trihexagonal Slither Link

The first kite in the shifted row shares one side with the fifth kite in the row above.
A loop around that first kite also touches its two neighbours in the same hexagon.
-/

namespace CSLibExtTest.Complexity.NPComplete.DeltoidalTrihexagonalSlitherLink

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.DeltoidalTrihexagonalSlitherLink

private abbrev puzzle : DeltoidalTrihexagonalSlitherLinkInstance :=
  [[[1, 1, 1, 1, 2, 1]], [[5, 2, 1, 1, 1, 2]]]

example : s((2, 2), (3, 2)) ∈ kiteSides 0 0 4 ∧ s((3, 2), (2, 2)) ∈ kiteSides 0 1 0 := by
  simp only [kiteSides_eq, kites_eq]
  decide

private theorem edges : (Graph puzzle).Adj (4, 3) (2, 3) ∧ (Graph puzzle).Adj (2, 3) (2, 2) ∧
    (Graph puzzle).Adj (2, 2) (3, 2) ∧ (Graph puzzle).Adj (3, 2) (4, 3) := by
  simp only [graph_eq, height_eq, width_eq, kiteSides_eq, kites_eq]
  decide

private theorem solved : deltoidalTrihexagonalSlitherLinkDec (bitEncode puzzle) = true := by
  let p : (Graph puzzle).Walk (4, 3) (4, 3) :=
    .cons edges.1 (.cons edges.2.1 (.cons edges.2.2.1 (.cons edges.2.2.2 .nil)))
  rw [decision_iff]
  refine ⟨puzzle, bitDecode_bitEncode _, ?_, ?_⟩
  · simp only [wellFormed_eq, height_eq, width_eq]
    decide
  rw [feasible_iff]
  refine ⟨_, p, ?_, ?_⟩
  · simp only [p, SimpleGraph.Walk.cons_isCycle_iff, SimpleGraph.Walk.isPath_def,
      SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, SimpleGraph.Walk.edges_cons,
      SimpleGraph.Walk.edges_nil]
    decide
  · simp only [height_eq, width_eq, clue_eq, kiteSides_eq, kites_eq,
      p, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil]
    decide

-- Five entries do not describe a hexagon, even if all five are unconstrained.
private abbrev shortHex : DeltoidalTrihexagonalSlitherLinkInstance := [[[0, 0, 0, 0, 0]]]

example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧
    (∃ y : List Bool, y.length ≤ p.eval (bitEncode puzzle).length ∧ V (bitEncode puzzle, y)) ∧
    (∀ y : List Bool, y.length ≤ p.eval (bitEncode shortHex).length → ¬ V (bitEncode shortHex, y)) ∧
    (∀ y : List Bool, y.length ≤ p.eval 1 → ¬ V ([true], y)) := by
  obtain ⟨p, V, hV, spec⟩ := deltoidalTrihexagonalSlitherLink_mem_NP
  refine ⟨p, V, hV, (spec _).mp solved, ?_, ?_⟩
  · intro y hy ok
    have h := (spec _).mpr ⟨y, hy, ok⟩
    have invalid : ¬ WellFormed shortHex := by
      simp only [wellFormed_eq, height_eq, width_eq]
      decide
    simp [decision_iff, bitDecode_bitEncode, invalid] at h
  · intro y hy ok
    have h := (spec [true]).mpr ⟨y, hy, ok⟩
    have invalid : bitDecode (α := DeltoidalTrihexagonalSlitherLinkInstance) [true] = none := rfl
    simp [decision_iff, invalid] at h

end CSLibExtTest.Complexity.NPComplete.DeltoidalTrihexagonalSlitherLink
