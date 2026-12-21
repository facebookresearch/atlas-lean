/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.CographEdgeDeletionMemNP

/-! # Tests for the COGRAPH EDGE DELETION verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.CographEdgeDeletion

open MetaMathlibExt.BitstringEncoding SimpleGraph

example : cographEdgeDeletionDec ∈ Cslib.Complexity.NP := cographEdgeDeletion_mem_NP

-- A reversed pair cannot stand in for a deleted edge, nor can the two lists overlap.
example : partitionB (bitEncode ([(0, 1)] : Edges))
    (bitEncode (([(1, 0)], []) : Edges × Edges)) = false := by decide

example : partitionB (bitEncode ([(0, 1)] : Edges))
    (bitEncode (([(0, 1)], [(0, 1)]) : Edges × Edges)) = false := by decide

-- It is not enough for both lists to be subsets: an edge cannot disappear for free.
example : partitionB (bitEncode ([(0, 1), (1, 2)] : Edges))
    (bitEncode (([], [(1, 2)]) : Edges × Edges)) = false := by decide

-- Delete the only edge of a large sparse graph. The same certificate fails at budget zero.
example (path : Bits → Bool) (spec : ∀ x (i : GraphColoring.GraphColoringInstance),
    bitDecode x = some i → GraphColoring.WellFormed i →
      (path x = true ↔ (pathGraph 4).IsIndContained (GraphColoring.Graph i))) (k : ℕ) :
    verify path (bitEncode ((2 ^ 64, [(0, 1)], k) : CographEdgeDeletionInstance),
      bitEncode (([(0, 1)], []) : Edges × Edges)) = true ↔ 1 ≤ k := by
  rw [verify_iff spec (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  have h : ¬ (pathGraph 4).IsIndContained (Cslib.Complexity.Karp.edgeGraph (2 ^ 64) []) := by
    rintro ⟨f⟩
    have adj := f.map_adj_iff.mpr (show (pathGraph 4).Adj 0 1 by decide)
    simp [Cslib.Complexity.Karp.edgeGraph] at adj
  simp [WellFormed, Split]
  exact fun _ => h

end MetaMathlibExt.Complexity.NPComplete.CographEdgeDeletion
