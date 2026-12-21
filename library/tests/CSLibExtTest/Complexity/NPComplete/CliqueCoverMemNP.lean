/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.CliqueCoverMemNP

/-!
# Tests of the sparse CLIQUE COVER verifier
-/

namespace CSLibExtTest.Complexity.NPComplete.CliqueCoverMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.CliqueCover

example : cliqueCoverDec ∈ Cslib.Complexity.NP := cliqueCover_mem_NP

-- Unlisted isolated vertices each use one label, without a record in the certificate.
example : check 0 [] 0 0 [] 0 = true := by decide
example : check 1 [] 0 0 [] 1 = false := by decide
example : check (2 ^ 40) [] (2 ^ 40) 0 [] (2 ^ 40) = true := by decide
example : check (2 ^ 40) [] 1 0 [] 1 = false := by decide

-- A triangle with representative 1 and an isolated vertex. Edge orientation does not matter.
example : verifyCover (bitEncode ((4, [(1, 0), (1, 2), (0, 2)], 2) : CliqueCoverInstance),
    bitEncode ((2, [(0, 1), (2, 1)], 2) : Certificate)) = true := by
  rw [verifyCover_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- Two edges to the representative do not suffice if the other two vertices are nonadjacent.
example : check 3 [(0, 1), (1, 2)] 1 2 [(0, 1), (2, 1)] 1 = false := by decide

-- Neither a chain of representatives nor two records for the same vertex can save a label.
example : check 3 [(0, 1), (1, 2)] 1 2 [(0, 1), (1, 2)] 1 = false := by decide
example : check 3 [(0, 1), (1, 2)] 1 2 [(1, 0), (1, 2)] 1 = false := by decide
example : check 3 [(0, 1)] 1 2 [(0, 1), (0, 1)] 1 = false := by decide

-- `[false]` is a noncanonical encoding of 2. Both isolated vertices need labels.
example : verifyCover (delimit [false] ++ (delimit [] ++ [false]),
    bitEncode ((0, [], 2) : Certificate)) = true := by decide

-- Malformed graphs and undecodable inputs are rejected.
example : check 2 [(0, 1), (1, 0)] 2 0 [] 2 = false := by decide
example : check 2 [(0, 2)] 2 0 [] 2 = false := by decide
example : verifyCover ([true], bitEncode ((0, [], 0) : Certificate)) = false := by decide
example : cliqueCoverDec [true] = false := rfl

end CSLibExtTest.Complexity.NPComplete.CliqueCoverMemNP
