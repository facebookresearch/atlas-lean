/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsTwoMemNP

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsTwo

open MetaMathlibExt.BitstringEncoding
open PartitionIntoPerfectMatchings (PartitionIntoPerfectMatchingsInstance)

example : partitionIntoPerfectMatchingsTwoDec ∈ Cslib.Complexity.NP :=
  partitionIntoPerfectMatchingsTwo_mem_NP

-- A single edge can use a single colour, even when listed in reverse order.
example : verify (bitEncode ((2, [(1, 0)], 2) : PartitionIntoPerfectMatchingsInstance),
    delimit (bitEncode [0, 1, 2]) ++ bitEncode [false, false]) = true := by
  rw [verify, test_true]
  unfold accepts covers simple matched mate occurs inEdges
  decide

-- Omitting vertex 2 from the scan must not hide an isolated vertex.
example : verify (bitEncode ((3, [(0, 1)], 2) : PartitionIntoPerfectMatchingsInstance),
    delimit (bitEncode [0, 1]) ++ bitEncode [true, true, false]) = false := by
  rw [Bool.eq_false_iff, ne_eq, verify, test_true]
  intro h
  have hc := h.2.2.2.1
  unfold covers inEdges at hc
  exact absurd hc (by decide)

-- Equality is checked at distinct positions, not just by edge-list membership.
example : ¬simple (bitEncode [0, 1, 2]) (bitEncode ([(0, 1), (0, 1)] : List (ℕ × ℕ))) 2 := by
  unfold simple occurs inEdges
  decide

-- An incomplete first frame is rejected for every certificate.
example (w : List Bool) : verify ([true], w) = false := by
  rw [Bool.eq_false_iff, ne_eq, verify, test_true]
  exact fun h => Bool.false_ne_true h.1

#print axioms partitionIntoPerfectMatchingsTwo_mem_NP

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsTwo
