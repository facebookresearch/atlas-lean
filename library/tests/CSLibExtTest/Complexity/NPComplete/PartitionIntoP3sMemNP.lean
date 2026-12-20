/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.PartitionIntoP3sMemNP

/-!
# Tests for the path partition verifier
-/

namespace CSLibExtTest.Complexity.NPComplete.PartitionIntoP3sMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.PartitionIntoP3s

-- No final comparison with the sentinel is needed for the empty partition.
example : verify (bitEncode ((0, []) : PartitionIntoP3sInstance),
    bitEncode (([], [], []) : Certificate)) = true := by decide

-- Edges can be traversed backwards and the path need not be induced.
example : verify (bitEncode ((3, [(1, 0), (2, 1), (0, 2)]) : PartitionIntoP3sInstance),
    bitEncode (([(1, 0), (2, 1), (0, 2)], [0, 1, 2], [(0, 1, 2)]) : Certificate)) = true := by
  rw [verify_iff]
  exact ⟨_, _, bitDecode_bitEncode _, bitDecode_bitEncode _, by decide⟩

-- Two paths have six slots but both use vertex 2 and neither uses vertex 5.
example : check (6, [(0, 1), (1, 2), (2, 3), (3, 4)])
    ([(0, 1), (1, 2), (2, 3), (3, 4)], [0, 1, 2, 3, 4, 5], [(0, 1, 2), (2, 3, 4)]) = false := by
  decide

-- Repeating a vertex in the purported enumeration cannot hide missing coverage.
example : check (6, [(0, 1), (1, 2), (2, 3), (3, 4)])
    ([(0, 1), (1, 2), (2, 3), (3, 4)], [0, 1, 2, 2, 3, 4], [(0, 1, 2), (2, 3, 4)]) = false := by
  decide

-- A triple with all vertices but only one edge fails the path test.
example : check (3, [(0, 1)]) ([(0, 1)], [0, 1, 2], [(0, 1, 2)]) = false := by decide

example (w : List Bool) : verify ([true], w) = false := by
  have hd : bitDecode (α := PartitionIntoP3sInstance) [true] = none := rfl
  simp [verify, hd]

example (x : List Bool) : verify (x, [true]) = false := by
  have hd : bitDecode (α := Certificate) [true] = none := rfl
  simp [verify, hd]

end CSLibExtTest.Complexity.NPComplete.PartitionIntoP3sMemNP
