/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.BChromaticNumberMemNP

/-!
# Tests of the sparse b-colouring certificate
-/

namespace CSLibExtTest.Complexity.NPComplete.BChromaticNumberMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.BChromaticNumber

-- The empty graph can use no colours. A nonempty edgeless graph needs one representative.
example : check (0, [], 0) (0, [], []) = true := by decide
example : check (1, [], 0) (0, [], []) = false := by decide
example : check (1000000, [], 1) (1, [], [(0, 999999)]) = true := by decide
example : check (0, [], 1) (1, [], [(0, 0)]) = false := by decide

-- One edge witnesses both directions. The palette may exceed the threshold.
example : check (3, [(1, 0)], 1) (2, [(0, 1)], [(0, 1), (1, 0)]) = true := by decide

-- An isolated vertex cannot stand in for the first representative.
example : check (3, [(1, 0)], 2) (2, [(0, 1)], [(0, 2), (1, 0)]) = false := by decide

-- Repeating a colour cannot hide the absence of another class.
example : check (2, [(0, 1)], 2) (2, [(0, 1)], [(0, 0), (0, 0)]) = false := by decide

-- A proper three-colouring of a path need not be a b-colouring.
example : check (3, [(0, 1), (1, 2)], 3)
    (3, [(0, 1), (1, 2)], [(0, 0), (1, 1), (2, 2)]) = false := by decide

-- The bit-string verifier rejects both an undecodable input and a reversed duplicate edge.
example (w : List Bool) : verify ([true], w) = false := by rfl
example : verify (bitEncode ((2, [(0, 1), (1, 0)], 2) : BChromaticNumberInstance),
    bitEncode ((2, [(0, 1), (1, 0)], [(0, 0), (1, 1)]) : Certificate)) = false := by
  simp only [verify, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
  rw [raw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

end CSLibExtTest.Complexity.NPComplete.BChromaticNumberMemNP
