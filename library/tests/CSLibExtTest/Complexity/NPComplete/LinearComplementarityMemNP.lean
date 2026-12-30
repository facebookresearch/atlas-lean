/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.LinearComplementarityMemNP

namespace MetaMathlibExt.Complexity.NPComplete.LinearComplementarity

open MetaMathlibExt.BitstringEncoding

-- The one-dimensional instance with slack `2z - 1`.
private def input := bitEncode ((1, [[(2, 0)]], [(0, 1)]) : LinearComplementarityInstance)

-- `z = 1/2` makes the slack zero.
example : verify (input, bitEncode ((2, [(1, (0, 1))]) : Cert)) = true := by decide +kernel

-- `z = 1` and its slack are both positive.
example : verify (input, bitEncode ((2, [(2, (0, 1))]) : Cert)) = false := by decide +kernel

-- `z = 0` makes the slack negative.
example : verify (input, bitEncode ((2, [(0, (0, 1))]) : Cert)) = false := by decide +kernel

-- A zero denominator would make both sides of the scaled equation vanish.
example : verify (input, bitEncode ((0, [(0, (0, 1))]) : Cert)) = false := by decide

-- Replacing the copy of `q` by zero would wrongly make `z = 0` feasible.
example : verify (input, bitEncode ((2, [(0, (0, 0))]) : Cert)) = false := by decide

-- Truncated input and certificate frames are rejected.
example : verify ([true], bitEncode ((2, [(1, (0, 1))]) : Cert)) = false := by decide
example : verify (input, [true]) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.LinearComplementarity
