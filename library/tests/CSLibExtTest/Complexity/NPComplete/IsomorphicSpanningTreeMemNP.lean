/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.IsomorphicSpanningTreeMemNP

/-! # ISOMORPHIC SPANNING TREE: certificates for edgeless graphs -/

namespace CSLibExtTest.Complexity.NPComplete.IsomorphicSpanningTreeMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.IsomorphicSpanningTree

private def edgeless (n : ℕ) := bitEncode ((n, [], n, []) : IsomorphicSpanningTreeInstance)

-- There are no endpoints on which to test the permutation. Only the singleton is a tree.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧ ∀ n : ℕ,
      (∃ w : List Bool, w.length ≤ p.eval (edgeless n).length ∧ R (edgeless n, w) = true) ↔
        n = 1 := by
  obtain ⟨p, R, hp, hr⟩ := isomorphicSpanningTree_mem_NP
  refine ⟨p, R, hp, fun n => ?_⟩
  rw [← hr]
  simp only [edgeless, isomorphicSpanningTreeDec, bitDecode_bitEncode, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨-, -, ht⟩, -⟩
    have hc := (SimpleGraph.isTree_iff_connected_and_card.mp ht).2
    have he : TreeGraph (n, [], n, []) = ⊥ := by
      ext u v
      simp [TreeGraph, Cslib.Complexity.Karp.edgeGraph]
    rw [he] at hc
    simpa using hc.symm
  · rintro rfl
    have ht : (Cslib.Complexity.Karp.edgeGraph 1 []).IsTree := SimpleGraph.IsTree.of_subsingleton
    exact ⟨⟨by simp, by simp, ht⟩, _, le_rfl, ht, ⟨SimpleGraph.Iso.refl⟩⟩

end CSLibExtTest.Complexity.NPComplete.IsomorphicSpanningTreeMemNP
