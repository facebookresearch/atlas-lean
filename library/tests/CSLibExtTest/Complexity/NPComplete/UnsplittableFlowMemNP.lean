/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.UnsplittableFlowMemNP

/-!
# Tests of UNSPLITTABLE FLOW membership in NP

Exercise the verifier guarantee with a large congestion bound, an edge stored in the reverse
orientation, an empty set of commodities, a duplicated undirected edge and a truncated input.
-/

namespace CSLibExtTest.Complexity.NPComplete.UnsplittableFlowMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.UnsplittableFlow

private abbrev reverseEdge : UnsplittableFlowInstance :=
  (2, [(1, 0, 3)], 0, [(1, 3)], 2 ^ 64)

private theorem backward : (Graph reverseEdge : SimpleGraph (Fin 2)).Adj 0 1 := by
  simp [Graph, Cslib.Complexity.Karp.edgeGraph]

private theorem reverseEdge_yes : unsplittableFlowDec (bitEncode reverseEdge) = true := by
  simp only [unsplittableFlowDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, fun hs ht => ?_⟩
  refine ⟨fun j => match j with | 0 => ⟨.cons backward .nil, by simp⟩, ?_⟩
  decide +revert

private abbrev duplicate : UnsplittableFlowInstance :=
  (2, [(1, 0, 3), (0, 1, 4)], 0, [(1, 3)], 1)

private theorem duplicate_no : unsplittableFlowDec (bitEncode duplicate) = false := by
  have h : ¬WellFormed duplicate := by unfold WellFormed; decide
  simp [unsplittableFlowDec, bitDecode_bitEncode, h]

example :
    unsplittableFlowDec (bitEncode ((1, [], 0, [], 1) : UnsplittableFlowInstance)) = true := by
  simp only [unsplittableFlowDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by unfold WellFormed; decide, fun _ _ => ⟨fun j => Fin.elim0 j, by simp⟩⟩

example : ∃ (p : Polynomial ℕ) (v : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime v ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode reverseEdge).length ∧
      v (bitEncode reverseEdge, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode duplicate).length →
      v (bitEncode duplicate, w) ≠ true) ∧
    (∀ w : List Bool, w.length ≤ p.eval 1 → v ([true], w) ≠ true) := by
  obtain ⟨p, v, hv, h⟩ := unsplittableFlow_mem_NP
  refine ⟨p, v, hv, (h _).mp reverseEdge_yes, fun w hw he => ?_, fun w hw he => ?_⟩
  · exact Bool.false_ne_true (duplicate_no.symm.trans ((h _).mpr ⟨w, hw, he⟩))
  · exact Bool.false_ne_true ((h [true]).mpr ⟨w, hw, he⟩)

end CSLibExtTest.Complexity.NPComplete.UnsplittableFlowMemNP
