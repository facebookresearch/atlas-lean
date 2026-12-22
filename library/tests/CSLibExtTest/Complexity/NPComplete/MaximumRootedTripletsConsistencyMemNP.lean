/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MaximumRootedTripletsConsistencyMemNP

/-!
# Tests for the sparse rooted triplet verifier
-/

namespace CSLibExtTest.Complexity.NPComplete.MaximumRootedTripletsConsistencyMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MaximumRootedTripletsConsistency

example : maximumRootedTripletsConsistencyDec ∈ Cslib.Complexity.NP :=
  maximumRootedTripletsConsistency_mem_NP

-- A zero threshold needs no clusters, regardless of how many species there are.
example (n : ℕ) (hn : 0 < n) :
    verify (bitEncode ((n, [], 0) : MaximumRootedTripletsConsistencyInstance),
      bitEncode (([], []) : Certificate)) = true := by
  rw [verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  simp [Good, WellFormed, hn]

-- One cluster can witness two triplets; no other leaves need appear in the certificate.
example : verify (bitEncode ((100, [(0, 1, 2), (0, 1, 3)], 2) :
    MaximumRootedTripletsConsistencyInstance),
    bitEncode (([(0, 1, 3), (0, 1, 2)], [[0, 1]]) : Certificate)) = true := by
  rw [verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  simp [Good, WellFormed, List.subset_def]

-- Clusters that witness their triplets separately but cross are rejected.
example : verify (bitEncode ((3, [(0, 1, 2), (0, 2, 1)], 2) :
    MaximumRootedTripletsConsistencyInstance),
    bitEncode (([(0, 1, 2), (0, 2, 1)], [[0, 1], [0, 2]]) : Certificate)) = false := by
  rw [Bool.eq_false_iff, ne_eq, verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  intro h
  have hcross := h.2.2.2.2.2.1 [0, 1] (by simp) [0, 2] (by simp)
  revert hcross
  decide

-- The outgroup `2` can be written with or without its leading one. These are duplicates.
example : distinct (delimit (bitEncode ((0, 1, 2) : Triple)) ++
    delimit (delimit [] ++ delimit [true] ++ [false])) = false := by
  rw [Bool.eq_false_iff, ne_eq, distinct_iff (L := [(0, 1, 2), (0, 1, 2)]) (by rfl)]
  simp

end CSLibExtTest.Complexity.NPComplete.MaximumRootedTripletsConsistencyMemNP
