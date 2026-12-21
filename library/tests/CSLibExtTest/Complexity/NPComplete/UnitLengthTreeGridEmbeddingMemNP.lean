/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UnitLengthTreeGridEmbeddingMemNP
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Tactic.FinCases

/-!
# Tests for unit-length tree embedding in the grid

The singleton needs no endpoint comparisons. A triangle with an isolated vertex passes the
edge-count test, but no bounded certificate should pass the verifier.
-/

namespace CSLibExtTest.Complexity.NPComplete.UnitLengthTreeGridEmbeddingMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.UnitLengthTreeGridEmbedding

private abbrev oneVertex : UnitLengthTreeGridEmbeddingInstance := (1, [])
private abbrev disconnected : UnitLengthTreeGridEmbeddingInstance := (4, [(0, 1), (1, 2), (2, 0)])

private theorem accepts_one : unitLengthTreeGridEmbeddingDec (bitEncode oneVertex) = true := by
  classical
  simp only [unitLengthTreeGridEmbeddingDec, bitDecode_bitEncode, decide_eq_true_eq]
  have h : Graph oneVertex = SimpleGraph.starGraph 0 := by
    ext u v
    rw [Subsingleton.elim u v]
    simp
  refine ⟨⟨by decide, h.symm ▸ SimpleGraph.isTree_starGraph 0⟩,
    ⟨⟨⟨fun _ => 0, fun {u v} huv => ?_⟩, fun _ _ _ => Subsingleton.elim _ _⟩⟩⟩
  exact (huv.ne (Subsingleton.elim u v)).elim

private theorem rejects_disconnected :
    unitLengthTreeGridEmbeddingDec (bitEncode disconnected) = false := by
  classical
  simp only [unitLengthTreeGridEmbeddingDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨hw, _⟩
  obtain ⟨v, hv⟩ := (hw.2.connected 3 0).nonempty_neighborSet_left (by decide)
  change (Graph disconnected).Adj 3 v at hv
  rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hv
  fin_cases v <;> revert hv <;> decide

example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode oneVertex).length ∧
      V (bitEncode oneVertex, w) = true) ∧
    ¬ ∃ w : List Bool, w.length ≤ p.eval (bitEncode disconnected).length ∧
      V (bitEncode disconnected, w) = true := by
  obtain ⟨p, V, hV, h⟩ := unitLengthTreeGridEmbedding_mem_NP
  refine ⟨p, V, hV, (h _).mp accepts_one, fun hw => ?_⟩
  have := (h _).mpr hw
  rw [rejects_disconnected] at this
  contradiction

end CSLibExtTest.Complexity.NPComplete.UnitLengthTreeGridEmbeddingMemNP
