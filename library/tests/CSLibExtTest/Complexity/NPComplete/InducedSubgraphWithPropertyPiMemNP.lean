/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.InducedSubgraphWithPropertyPiMemNP

/-!
# Tests for the sparse induced-subgraph certificate
-/

namespace MetaMathlibExt.Complexity.NPComplete.InducedSubgraphWithPropertyPi

open MetaMathlibExt.BitstringEncoding

example (Φ : GraphProperty) (h : IsHereditary Φ) (hn : IsNontrivial Φ)
    (hp : propertyDec Φ ∈ MetaMathlibExt.ComplexityTheory.P) :
    inducedSubgraphWithPropertyPiDec Φ ∈ Cslib.Complexity.NP :=
  inducedSubgraphWithPropertyPi_mem_NP Φ h hn hp

-- Choosing the whole graph needs no table entries when every vertex is isolated.
example (n : ℕ) (hn : 0 < n) (Φ : GraphProperty) :
    verify Φ (bitEncode ((n, [], n) : InducedSubgraphWithPropertyPiInstance),
      delimit [] ++ []) = true ↔ Φ n (Cslib.Complexity.Karp.edgeGraph n []) := by
  rw [verify_iff Φ (bitDecode_bitEncode _) (R := []) (D := []) (by rfl) (by rfl)]
  simp [WellFormed, SimpleEdgeList, Valid, Covers, hn]

-- Swapping 0 and 2 moves the centre of the path outside the prefix {0, 1}.
example : table (bitEncode 3) (bitEncode 2) (bitEncode ([(0, 1), (0, 2)] : Pairs))
    (bitEncode ([(0, 2), (1, 1), (2, 0)] : Pairs)) (bitEncode ([] : Pairs)) = true := by
  decide

-- A missing induced edge, a missing endpoint and a collision of labels all fail.
example : table (bitEncode 3) (bitEncode 2) (bitEncode ([(0, 1)] : Pairs))
    (bitEncode ([(0, 0), (1, 1)] : Pairs)) [] = false := by decide

example : table (bitEncode 3) (bitEncode 2) (bitEncode ([(0, 1)] : Pairs))
    (bitEncode ([(0, 2)] : Pairs)) [] = false := by decide

example : table (bitEncode 3) (bitEncode 2) (bitEncode ([(0, 1)] : Pairs))
    (bitEncode ([(0, 2), (1, 2)] : Pairs)) [] = false := by decide

-- The purported induced graph cannot acquire an edge on unrecorded labels.
example : table (bitEncode 3) (bitEncode 2) [] [] (bitEncode ([(0, 1)] : Pairs)) = false := by
  decide

end MetaMathlibExt.Complexity.NPComplete.InducedSubgraphWithPropertyPi
