/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.VertexRankingMemNP

/-!
# Sparse instances of VERTEX RANKING

The same verifier must handle arbitrarily many isolated vertices and reject a repeated edge,
even though repeating an edge does not change the underlying simple graph.
-/

namespace CSLibExtTest.Complexity.NPComplete.VertexRankingMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.GraphColoring (GraphColoringInstance Graph)
open MetaMathlibExt.Complexity.NPComplete.VertexRanking

private abbrev isolated (n : ℕ) : GraphColoringInstance := (n + 1, [], 1)

private theorem isolated_yes (n : ℕ) : vertexRankingDec (bitEncode (isolated n)) = true := by
  simp only [vertexRankingDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by simp [WellFormed, MetaMathlibExt.Complexity.NPComplete.GraphColoring.WellFormed],
    fun _ => 0, ?_⟩
  intro u v p _ huv _
  obtain ⟨d, -, -, -⟩ := p.exists_boundary_dart {u} rfl (by simpa [eq_comm] using huv)
  have h := d.adj
  simp [Graph, isolated, Cslib.Complexity.Karp.edgeGraph] at h

private abbrev repeated : GraphColoringInstance := (2, [(0, 1), (0, 1)], 2)

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∀ n, ∃ w : List Bool, w.length ≤ p.eval (bitEncode (isolated n)).length ∧
      R (bitEncode (isolated n), w) = true) ∧
    ¬ ∃ w : List Bool, w.length ≤ p.eval (bitEncode repeated).length ∧
      R (bitEncode repeated, w) = true := by
  obtain ⟨p, R, hR, spec⟩ := vertexRanking_mem_NP
  refine ⟨p, R, hR, fun n => (spec _).mp (isolated_yes n), ?_⟩
  rw [← spec]
  have h : ¬ WellFormed repeated := by
    unfold WellFormed MetaMathlibExt.Complexity.NPComplete.GraphColoring.WellFormed
    decide
  simp [vertexRankingDec, bitDecode_bitEncode, h]

end CSLibExtTest.Complexity.NPComplete.VertexRankingMemNP
