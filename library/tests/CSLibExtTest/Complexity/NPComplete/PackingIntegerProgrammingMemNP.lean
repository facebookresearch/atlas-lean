/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.PackingIntegerProgrammingMemNP

/-!
# Tests of the packing integer programming verifier
-/

namespace MetaMathlibExt.Complexity.NPComplete.PackingIntegerProgramming

open MetaMathlibExt.BitstringEncoding (bitEncode)

private def twoColumns (row : List (ℕ × ℕ)) (bound : ℕ × ℕ) : PackingIntegerProgrammingInstance :=
  ([row], [bound], [(1, 2), (1, 2)], 1)

-- Both inequalities are tight: 1/2 + 2/3 = 7/6 and 1/2 + 1/2 = 1.
example : verify (bitEncode (twoColumns [(1, 2), (2, 3)] (7, 6)), [true, true]) = true := by
  decide +kernel

-- Selecting just the first column misses the objective.
example : verify (bitEncode (twoColumns [(1, 2), (2, 3)] (7, 6)), [true, false]) = false := by
  decide +kernel

-- Lowering the capacity to one rules out selecting both columns.
example : verify (bitEncode (twoColumns [(1, 2), (2, 3)] (1, 1)), [true, true]) = false := by
  decide +kernel

-- A zero denominator and a short row each invalidate the instance.
example : verify (bitEncode (twoColumns [(0, 0), (1, 2)] (1, 1)), [true, true]) = false := by
  decide +kernel

example : verify (bitEncode (twoColumns [(1, 2)] (1, 1)), [true, true]) = false := by
  decide +kernel

end MetaMathlibExt.Complexity.NPComplete.PackingIntegerProgramming
