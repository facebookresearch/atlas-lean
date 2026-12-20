/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TriangleQueryResilienceMemNP

/-!
# Tests for the triangle query verifier

Deleting the shared edge breaks both triangles. Deleting an edge of just one does not.
The tests also cover a zero budget, an initially false query and duplicate encodings.
-/

namespace CSLibExtTest.Complexity.NPComplete.TriangleQueryResilience

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.TriangleQueryResilience

private def shared (k : ℕ) : TriangleQueryResilienceInstance :=
  ([(0, 1)], [(1, 0), (1, 1)], [(0, 0), (1, 0)], k)

private def removeR := bitEncode (([(0, 1)], [], []) : Rows × Rows × Rows)

example : verify (bitEncode (shared 1), removeR) = true := by decide +kernel

example : verify (bitEncode (shared 0), removeR) = false := by decide +kernel

example : verify (bitEncode (shared 1), bitEncode (([], [], [(1, 0)]) : Rows × Rows × Rows)) =
    false := by decide +kernel

example : verify (bitEncode (([], [], [], 1) : TriangleQueryResilienceInstance), removeR) =
    false := by decide +kernel

-- `[false]` and `[false, true]` both decode to 2, so these distinct frames repeat a tuple.
example : distinctRows (delimit (delimit [false]) ++ delimit (delimit [false, true])) =
    false := by decide +kernel

example : triangleQueryResilienceDec (bitEncode (shared 1)) = true := by
  have h := sound (bitDecode_bitEncode (shared 1)) (w := removeR) (by decide +kernel)
  simpa only [triangleQueryResilienceDec, bitDecode_bitEncode, decide_eq_true_eq] using h

end CSLibExtTest.Complexity.NPComplete.TriangleQueryResilience
