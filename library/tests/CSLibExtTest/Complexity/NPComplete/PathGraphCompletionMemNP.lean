/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.PathGraphCompletionMemNP

/-! # Sparse path graph completion certificates -/

namespace CSLibExtTest.Complexity.NPComplete.PathGraphCompletionMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.PathGraphCompletion

private def star (k : ℕ) : PathGraphCompletionInstance := (1000, [(0, 1), (0, 2)], k)

-- The centre uses both branches. Each leaf has a singleton path, and the other 997 vertices
-- need no certificate rows.
private def fork : Cert := ([(0, 1), (0, 2)], [],
  [(0, 0, [0, 1], [0, 2]), (1, 1, [0, 1], [0, 1]), (2, 2, [0, 2], [0, 2])])

example : verify (bitEncode (star 0), bitEncode fork) = true := by
  simp only [verify, bitDecode_bitEncode]; decide

-- Coincident singleton paths add the edge between the leaves.
private def triangle : Cert := (fork.1, [(1, 2)],
  [(0, 0, [0], [0]), (1, 0, [0], [0]), (2, 0, [0], [0])])

example : verify (bitEncode (star 1), bitEncode triangle) = true := by
  simp only [verify, bitDecode_bitEncode]; decide

example : verify (bitEncode (star 0), bitEncode triangle) = false := by
  simp only [verify, bitDecode_bitEncode]; decide

-- An affordable fill is not enough: the witness must actually account for the extra edge.
example : verify (bitEncode (star 1), bitEncode ((triangle.1, [], triangle.2.2) : Cert)) =
    false := by
  simp only [verify, bitDecode_bitEncode]; decide

-- The first leaf shares label 1 but omits its ancestor 0.
private def inconsistent : Cert := (fork.1, [],
  [(0, 0, [0, 1], [0, 2]), (1, 1, [1], [1]), (2, 2, [0, 2], [0, 2])])

example : verify (bitEncode (star 0), bitEncode inconsistent) = false := by
  simp only [verify, bitDecode_bitEncode]; decide

example : verify (bitEncode ((2, [(0, 1), (1, 0)], 1) : PathGraphCompletionInstance),
    bitEncode ([(0, 1), (1, 0)], triangle.2)) = false := by
  simp only [verify, bitDecode_bitEncode]; decide

example : verify ([], bitEncode fork) = false := by decide
example : verify (bitEncode (star 0), []) = false := by decide

end CSLibExtTest.Complexity.NPComplete.PathGraphCompletionMemNP
