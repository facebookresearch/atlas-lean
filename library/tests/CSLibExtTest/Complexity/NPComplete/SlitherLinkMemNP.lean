/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.SlitherLinkMemNP

/-!
# Slither Link verifier tests

The loop around a `1 × 2` board puts three sides of its left cell on the loop, matching that
cell's number `3`. The verifier must reject every bounded certificate for a board whose rows have
different lengths.
-/

namespace CSLibExtTest.Complexity.NPComplete.SlitherLink

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.SlitherLink
open MetaMathlibExt.Complexity.NPComplete (SlitherLink.Lattice)

private abbrev board : SlitherLinkInstance := [[4, 0]]

private theorem adj_of {a b : Point board}
    (h : (a.1.val + 1 = b.1.val ∨ b.1.val + 1 = a.1.val) ∧ a.2 = b.2 ∨
      (a.2.val + 1 = b.2.val ∨ b.2.val + 1 = a.2.val) ∧ a.1 = b.1) :
    (SlitherLink.Lattice board).Adj a b := by
  simpa only [SlitherLink.Lattice, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj] using h

private abbrev outerLoop : (SlitherLink.Lattice board).Walk (0, 0) (0, 0) :=
  .cons (v := (0, 1)) (adj_of (by decide)) <|
    .cons (v := (0, 2)) (adj_of (by decide)) <|
      .cons (v := (1, 2)) (adj_of (by decide)) <|
        .cons (v := (1, 1)) (adj_of (by decide)) <|
          .cons (v := (1, 0)) (adj_of (by decide)) <|
            .cons (adj_of (by decide)) .nil

private theorem accepted : slitherLinkDec (bitEncode board) = true := by
  simp only [slitherLinkDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, (0, 0), outerLoop, ?_, ?_⟩
  · rw [SimpleGraph.Walk.cons_isCycle_iff, SimpleGraph.Walk.isPath_def]
    decide
  · decide

private abbrev ragged : SlitherLinkInstance := [[1], []]

example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧
    (∃ y : List Bool, y.length ≤ p.eval (bitEncode board).length ∧ V (bitEncode board, y)) ∧
    ¬ ∃ y : List Bool, y.length ≤ p.eval (bitEncode ragged).length ∧ V (bitEncode ragged, y) := by
  obtain ⟨p, V, hV, hv⟩ := slitherLink_mem_NP
  refine ⟨p, V, hV, (hv _).mp accepted, ?_⟩
  have hr : ¬ WellFormed ragged := by unfold WellFormed; decide
  rw [← hv]
  simp [slitherLinkDec, bitDecode_bitEncode, hr]

end CSLibExtTest.Complexity.NPComplete.SlitherLink
