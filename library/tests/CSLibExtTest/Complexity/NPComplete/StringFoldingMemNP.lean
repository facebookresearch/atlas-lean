/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.StringFoldingMemNP

/-! # Tests for the cubic string folding verifier -/

namespace CSLibExtTest.Complexity.NPComplete.StringFoldingMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.StringFolding

example : stringFoldingDec 3 ∈ Cslib.Complexity.NP := stringFolding_mem_NP

-- A square in the xz-plane has one nonconsecutive pair of neighbouring residues.
private def square := pack (bitEncode [0, 1, 1, 0])
  (pack (bitEncode [0, 0, 0, 0]) (bitEncode [0, 0, 1, 1]))

example : contact (bitEncode [2, 0, 1, 2]) square 0 3 = true := by decide
example : contact (bitEncode [2, 0, 1, 1]) square 0 3 = false := by decide
example : contact (bitEncode [2, 2, 2, 2]) square 0 1 = false := by decide
example : contact (bitEncode [2, 2, 2, 2]) square 0 2 = false := by decide

-- The same contact cannot be counted twice.
example : marked (pack (bitEncode [2, 0, 1, 2]) (pack square
    (pack (bitEncode [0, 0]) (bitEncode [3, 3])))) 0 1 = false := by decide

-- Skipping an index cannot bypass a failed walk check.
example : sweep walk (bitEncode (3 : ℕ)) square (bitEncode [0, 2]) = false := by decide

example : verify ([true], []) = false := by decide

end CSLibExtTest.Complexity.NPComplete.StringFoldingMemNP
