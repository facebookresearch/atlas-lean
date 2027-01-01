/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.PartitionIntoCliquesMonopolarMemNP

/-!
# Tests for the monopolar clique partition verifier

The cluster side and the clique partition are independent parts of the certificate.
-/

namespace CSLibExtTest.Complexity.NPComplete.PartitionIntoCliquesMonopolar

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesMonopolar

example : partitionIntoCliquesMonopolarDec ∈ Cslib.Complexity.NP :=
  partitionIntoCliquesMonopolar_mem_NP

private def accepts (n : ℕ) (E : List (ℕ × ℕ)) (K : ℕ) (B : List ℕ) (L : List (ℕ × ℕ)) :=
  verify (bitEncode (n, E, K), bitEncode (B, L.length, L))

-- A path with both edges oriented towards the centre. The centre alone meets both edges.
example : accepts 3 [(0, 1), (2, 1)] 2 [1] [(0, 1)] = true := by decide
-- The independent side contains an edge, or the cluster side lacks a shortcut.
example : accepts 3 [(0, 1), (2, 1)] 2 [0] [(0, 1)] = false := by decide
example : accepts 3 [(0, 1), (2, 1)] 2 [0, 1, 2] [(0, 1)] = false := by decide
-- Both leaves cannot join the centre's block unless the third edge is present.
example : accepts 3 [(0, 1), (2, 1)] 1 [1] [(0, 1), (2, 1)] = false := by decide
example : accepts 3 [(0, 1), (2, 1), (2, 0)] 1 [0, 1, 2] [(0, 1), (2, 1)] = true := by decide

-- No vertex records are needed for isolated vertices.
example : accepts 1000000 [] 1000000 [] [] = true := by decide
-- A noncanonical encoding of the vertex count 2.
example : verify (delimit [false] ++ bitEncode ([(0, 1)], 1),
    bitEncode ([0], 1, [(1, 0)])) = true := by decide

-- A zero bound, a reversed duplicate edge, and a duplicate assignment key.
example : accepts 0 [] 0 [] [] = false := by decide
example : accepts 2 [(0, 1), (1, 0)] 1 [1] [(0, 1)] = false := by decide
example : accepts 3 [(0, 1), (0, 2)] 1 [0] [(0, 1), (0, 2)] = false := by decide

-- Missing input or witness, and a false list length.
example : verify ([], bitEncode ([0], 1, [(1, 0)])) = false := by decide
example : verify (bitEncode (2, [(0, 1)], 1), []) = false := by decide
example : verify (bitEncode (2, [(0, 1)], 1), bitEncode ([0], 0, [(1, 0)])) = false := by decide

end CSLibExtTest.Complexity.NPComplete.PartitionIntoCliquesMonopolar
