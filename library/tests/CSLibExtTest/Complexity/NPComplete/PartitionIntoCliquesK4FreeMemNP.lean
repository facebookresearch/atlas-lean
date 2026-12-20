/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.PartitionIntoCliquesK4FreeMemNP
import all CSLibExt.Complexity.NPComplete.PartitionIntoCliquesSparseCertificate

/-!
# Sparse certificates for PARTITION INTO CLIQUES on K₄-free graphs

These examples exercise the verifier on encoded instances, including isolated vertices, invalid
redirections and a forbidden clique.
-/

namespace CSLibExtTest.Complexity.NPComplete.PartitionIntoCliquesK4FreeMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesK4Free
open MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesSparseCertificate

example : partitionIntoCliquesK4FreeDec ∈ Cslib.Complexity.NP :=
  partitionIntoCliquesK4Free_mem_NP

private def accepts (n : ℕ) (E : List (ℕ × ℕ)) (K : ℕ) (R : List (ℕ × ℕ)) : Bool :=
  verify (bitEncode (n, E, K), bitEncode (R.length, R))

-- The two arrows into vertex 1 form a triangle with it. The other vertices represent themselves.
example : accepts 1024 [(0, 1), (1, 2), (2, 0)] 1022 [(0, 1), (2, 1)] = true := by decide

-- With no savings required, even a very large edgeless graph needs no redirections.
example : accepts 1000000 [] 1000000 [] = true := by decide

-- The two vertices redirected to 1 are not adjacent to each other.
example : accepts 3 [(0, 1), (1, 2)] 1 [(0, 1), (2, 1)] = false := by decide

-- Neither chains nor two distinct targets for the same vertex are allowed.
example : accepts 3 [(0, 1), (1, 2)] 1 [(0, 1), (1, 2)] = false := by decide
example : accepts 3 [(0, 1), (1, 2)] 1 [(1, 0), (1, 2)] = false := by decide

-- A four-clique is forbidden even when every vertex could be a singleton.
example : accepts 4 [(0, 1), (2, 3), (2, 0), (0, 3), (1, 2), (3, 1)] 4 [] = false := by
  decide +kernel

-- A missing high bit on 2 still matches the edge (0, 2) in reverse.
example : joined (bitEncode ([(0, 2)] : List (ℕ × ℕ))) [false] [] = true := by decide

-- A zero bound, duplicate edges, a false length and a missing instance are rejected.
example : accepts 0 [] 0 [] = false := by decide
example : accepts 2 [(0, 1), (1, 0)] 2 [] = false := by decide
example : verify (bitEncode (2, [(0, 1)], 1), bitEncode (1, ([] : List (ℕ × ℕ)))) = false := by
  decide
example : verify ([], bitEncode (0, ([] : List (ℕ × ℕ)))) = false := by decide

end CSLibExtTest.Complexity.NPComplete.PartitionIntoCliquesK4FreeMemNP
