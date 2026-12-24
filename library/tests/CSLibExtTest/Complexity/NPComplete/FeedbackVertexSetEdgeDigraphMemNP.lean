/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.FeedbackVertexSetEdgeDigraphMemNP

/-!
# Sparse edge digraph certificates

A two-cycle embedded among isolated vertices needs only two rows. Deleting either vertex
breaks the cycle, but a zero-deletion certificate cannot use equal ranks around it.
-/

namespace CSLibExtTest.Complexity.NPComplete.FeedbackVertexSetEdgeDigraphMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetEdgeDigraph

private def sparse : FeedbackVertexSetEdgeDigraphInstance := (2 ^ 40, [(1, 0), (0, 1)], 1)

private def witness : Cert := ([(0, 1), (1, 0)], [0], [(0, 0, 1, 0), (1, 1, 0, 0)])

private theorem passes : Pass (sparse, witness) := by
  simp [Pass, sparse, witness, Ordered, Next, Covers, Compatible, Prod.Lex.toLex_lt_toLex]

example : ¬ Pass (sparse, witness.1, [], witness.2.2) := by
  simp [Pass, sparse, witness, Compatible]

-- One sorted entry cannot certify two repeated input arcs.
example : ¬ Pass ((2, [(0, 1), (0, 1)], 1), [(0, 1)], [0], witness.2.2) := by
  simp [Pass]

-- Duplicating the entry in the witness fails the strict order check.
example : ¬ Ordered [(0, 1), (0, 1)] := by
  simp [Ordered, Next]

-- Distinct vertices cannot stand for the same root arc, even if they are isolated.
example : ¬ Compatible [] [] (0, 1, 2, 0) (1, 1, 2, 0) := by
  simp [Compatible]

example : ∃ (p : Polynomial ℕ) (v : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime v ∧
    (∃ w, w.length ≤ p.eval (bitEncode sparse).length ∧ v (bitEncode sparse, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval 0 → v ([], w) ≠ true) := by
  classical
  obtain ⟨p, v, hv, h⟩ := feedbackVertexSetEdgeDigraph_mem_NP
  refine ⟨p, v, hv, (h _).mp ?_, fun w hw hyes => ?_⟩
  · simpa only [feedbackVertexSetEdgeDigraphDec, bitDecode_bitEncode, decide_eq_true_eq]
      using sound passes
  · have bad : feedbackVertexSetEdgeDigraphDec [] = false := rfl
    exact Bool.false_ne_true (bad.symm.trans ((h []).mpr ⟨w, hw, hyes⟩))

end CSLibExtTest.Complexity.NPComplete.FeedbackVertexSetEdgeDigraphMemNP
