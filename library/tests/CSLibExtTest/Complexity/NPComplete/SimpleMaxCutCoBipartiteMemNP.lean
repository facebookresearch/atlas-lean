/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.SimpleMaxCutCoBipartiteMemNP
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership

/-!
# Tests for SIMPLE MAX CUT on co-bipartite graphs

A single edge and an isolated vertex need different colorings for the cut and the complement.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutCoBipartite

open MetaMathlibExt.BitstringEncoding (bitEncode bitDecode_bitEncode)

example : simpleMaxCutCoBipartiteDec ∈ Cslib.Complexity.NP := simpleMaxCutCoBipartite_mem_NP

private def input := bitEncode ((3, [(1, 0)], 1) : MaxCut.MaxCutInstance)

-- The complement is the path 0–2–1. Its endpoints can have the same color.
example : verify (input, bitEncode (([(0, 1)], [(1, 0)], [(0, 1)],
    [(0, 0), (1, 0), (2, 1)]) : Certificate)) = true := by
  unfold input
  rw [verify_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- Repeating a row cannot hide the isolated vertex, even when the row count is correct.
example : verify (input, bitEncode (([(0, 1)], [(1, 0)], [(0, 1)],
    [(0, 0), (1, 0), (1, 0)]) : Certificate)) = false := by
  unfold input
  rw [verify_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- All three vertices cannot have the same color in the complement.
example : accepts 3 [(1, 0)] 1 [(0, 1)] [(1, 0)] [(0, 1)] [(0, 0), (1, 0), (2, 0)] = false := by
  decide

-- Separate directions are not two distinct edges of the cut.
example : accepts 2 [(1, 0), (0, 1)] 2 [(1, 0), (0, 1)] [(1, 0), (0, 1)]
    [(1, 0), (0, 1)] [(0, 0), (1, 0)] = false := by decide

-- A missing certificate is not the encoding of four empty lists.
example : verify (input, []) = false := by
  have h : MetaMathlibExt.BitstringEncoding.bitDecode (α := Certificate) [] = none := rfl
  simp [verify, h]

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutCoBipartite
