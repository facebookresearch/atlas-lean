/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.HexagonalSlitherLinkMemNP

/-!
# Hexagonal Slither Link verifier tests

A loop around the odd column shares one side with the even column. The same verifier must
reject every bounded certificate for a ragged grid.
-/

namespace CSLibExtTest.Complexity.NPComplete.HexagonalSlitherLink

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.HexagonalSlitherLink

private abbrev board : HexagonalSlitherLinkInstance := [[2], [7]]

private abbrev rightLoop : (Graph board).Walk (1, 1) (1, 1) :=
  .cons (v := (2, 1)) (by unfold Graph; decide) <|
    .cons (v := (2, 2)) (by unfold Graph; decide) <|
      .cons (v := (2, 3)) (by unfold Graph; decide) <|
        .cons (v := (1, 3)) (by unfold Graph; decide) <|
          .cons (v := (1, 2)) (by unfold Graph; decide) <|
            .cons (by unfold Graph; decide) .nil

private theorem accepted : hexagonalSlitherLinkDec (bitEncode board) = true := by
  simp only [hexagonalSlitherLinkDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, (1, 1), rightLoop, ?_, ?_⟩
  · rw [SimpleGraph.Walk.cons_isCycle_iff, SimpleGraph.Walk.isPath_def]
    decide
  · decide

private abbrev ragged : HexagonalSlitherLinkInstance := [[2], []]

example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧
    (∃ y : List Bool, y.length ≤ p.eval (bitEncode board).length ∧ V (bitEncode board, y)) ∧
    ¬ ∃ y : List Bool, y.length ≤ p.eval (bitEncode ragged).length ∧ V (bitEncode ragged, y) := by
  obtain ⟨p, V, hV, hv⟩ := hexagonalSlitherLink_mem_NP
  refine ⟨p, V, hV, (hv _).mp accepted, ?_⟩
  have hr : ¬ WellFormed ragged := by unfold WellFormed; decide
  rw [← hv]
  simp [hexagonalSlitherLinkDec, bitDecode_bitEncode, hr]

end CSLibExtTest.Complexity.NPComplete.HexagonalSlitherLink
