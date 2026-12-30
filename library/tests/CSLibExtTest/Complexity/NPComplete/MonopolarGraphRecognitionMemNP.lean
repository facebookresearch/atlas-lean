/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MonopolarGraphRecognitionMemNP

/-!
# Tests of the monopolar graph verifier

The two edges of the path point away from the middle vertex in the input. The other vertices
are isolated.
-/

namespace CSLibExtTest.Complexity.NPComplete.MonopolarGraphRecognitionMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MonopolarGraphRecognition

private def path : MonopolarGraphRecognitionInstance := (1000, [(1, 0), (1, 2)])

-- The cluster part cannot contain the whole path.
example : verify (bitEncode path, []) = false := by decide

-- Either the middle vertex or the two leaves can form the independent part.
example : verify (bitEncode path, bitEncode [1]) = true := by decide
example : verify (bitEncode path, bitEncode [0, 2]) = true := by decide
example : verify (bitEncode path, bitEncode [0, 1]) = false := by decide

-- Closing the triangle allows an empty independent part.
example : verify (bitEncode (3, [(1, 0), (1, 2), (2, 0)]), []) = true := by decide

-- A repeated edge in reverse order and an undecodable input are rejected.
example : verify (bitEncode (2, [(0, 1), (1, 0)]), []) = false := by decide
example : verify ([], []) = false := by decide

end CSLibExtTest.Complexity.NPComplete.MonopolarGraphRecognitionMemNP
