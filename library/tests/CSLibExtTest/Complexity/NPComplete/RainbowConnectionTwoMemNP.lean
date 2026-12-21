/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.RainbowConnectionTwoMemNP

/-!
# Tests for the two-color rainbow connectivity verifier
-/

namespace CSLibExtTest.Complexity.NPComplete.RainbowConnectionTwoMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.RainbowConnectionTwo

example : rainbowConnectionTwoDec ∈ Cslib.Complexity.NP := rainbowConnectionTwo_mem_NP

-- The two edges are listed pointing towards the middle vertex. The certificate can name
-- the red edge backwards.
private abbrev chain : RainbowConnectionTwoInstance := (3, [(0, 1), (2, 1)])

example : verify (bitEncode chain, bitEncode (([0, 1, 2], [(1, 0)]) : Certificate)) = true := by
  rw [verify_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- The same chain in one color fails; repeating a vertex cannot hide the failed pair.
example : check chain ([0, 1, 2], []) = false := by decide
example : check chain ([0, 1, 1], []) = false := by decide

-- A missing edge cannot be supplied by the red list.
example : check (2, []) ([0, 1], [(0, 1)]) = false := by decide

-- Even opposite orientations of a repeated edge are invalid.
example : check (2, [(0, 1), (1, 0)]) ([0, 1], []) = false := by decide

-- The singleton is connected; the empty graph is not.
example : check (1, []) ([0], []) = true := by decide
example : check (0, []) ([], []) = false := by decide

-- No frame for the vertex count.
example (w : List Bool) : verify ([], w) = false := by rfl

-- Noncanonical binary payload `[false]` also denotes 2. A single edge suffices.
private def twoVertices : List Bool :=
  delimit [false] ++ bitEncode ([(1, 0)] : List (ℕ × ℕ))

example : verify (twoVertices, bitEncode (([0, 1], []) : Certificate)) = true := by
  have hx : bitDecode (α := RainbowConnectionTwoInstance) twoVertices = some (2, [(1, 0)]) := by
    decide +kernel
  rw [verify_eq hx (bitDecode_bitEncode _)]
  decide

end CSLibExtTest.Complexity.NPComplete.RainbowConnectionTwoMemNP
