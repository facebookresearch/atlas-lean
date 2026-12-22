/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TreeTSpannerMemNP

/-!
# TREE t-SPANNER verifier tests

A path with alternating edge orientations tests both branches of the bounded search.
The empty edge list distinguishes a singleton tree from a graph with no vertices.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TreeTSpanner

open MetaMathlibExt.BitstringEncoding

private def pathEdges : List (ℕ × ℕ) := [(0, 1), (2, 1), (2, 3), (4, 3)]

example : within 4 pathEdges 0 4 = true := by decide
example : within 3 pathEdges 0 4 = false := by decide
example : within 0 [] 0 0 = true := by decide
example : within 4 [] 0 1 = false := by decide

-- Check both bounds on framed data, including the orientation opposite to the search order.
example : search 4 (bitEncode pathEdges) (bitEncode ([(4, 0)] : Edges)) = true := by
  rw [search_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

example : search 3 (bitEncode pathEdges) (bitEncode ([(4, 0)] : Edges)) = false := by
  rw [search_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- Even an always-accepting inner verifier cannot bypass the input decoder or its length bound.
example (p : Polynomial ℕ) (w : List Bool) : verify 4 p (fun _ => true) ([true], w) = false := by
  have hx : bitDecode (α := TreeTSpannerInstance) [true] = none := rfl
  simp [verify, hx]

example : bounded 0 (fun _ => true) [] [true] = false := by simp [bounded]

example : treeTSpannerDec 4 ∈ Cslib.Complexity.NP := treeTSpanner_mem_NP 4 le_rfl

example : treeTSpannerDec 4 (bitEncode ((0, []) : TreeTSpannerInstance)) = false := by
  simp only [treeTSpannerDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, T, -, ht, -⟩
  exact Nat.lt_irrefl 0 (Fin.pos_iff_nonempty.mpr ht.connected.nonempty)

example : treeTSpannerDec 4 (bitEncode ((1, []) : TreeTSpannerInstance)) = true := by
  simp only [treeTSpannerDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by simp [WellFormed], ⊥, bot_le, ?_, ?_⟩
  · refine ⟨⟨fun u v => by rw [Subsingleton.elim u v]⟩, SimpleGraph.isAcyclic_bot⟩
  · intro u v
    simp [Subsingleton.elim u v]

end MetaMathlibExt.Complexity.NPComplete.TreeTSpanner
