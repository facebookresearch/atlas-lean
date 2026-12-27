/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.CarpentersRulerFoldingMemNP

namespace MetaMathlibExt.Complexity.NPComplete.CarpentersRulerFolding

open MetaMathlibExt.BitstringEncoding (bitEncode delimit)

example : carpentersRulerFoldingDec ∈ Cslib.Complexity.NP := carpentersRulerFolding_mem_NP

-- The signed walk 0, 2, -1 translates to 1, 3, 0. Both endpoints of the interval occur.
example : verify (bitEncode (([2, 3], 3) : CarpentersRulerFoldingInstance),
    frames [record 1 0, record 3 2, record 0 3]) = true := by decide

-- A valid step that ends outside the interval must fail even at the last joint.
example : verify (bitEncode (([2], 2) : CarpentersRulerFoldingInstance),
    frames [record 1 0, record 3 2]) = false := by decide

-- The repeated length agrees, but the positions differ by only one.
example : verify (bitEncode (([2], 2) : CarpentersRulerFoldingInstance),
    frames [record 0 0, record 1 2]) = false := by decide

-- Neither changing a length in the certificate nor omitting its record works.
example : verify (bitEncode (([2], 2) : CarpentersRulerFoldingInstance),
    frames [record 0 0, record 1 1]) = false := by decide

example : verify (bitEncode (([2], 2) : CarpentersRulerFoldingInstance),
    frames [record 0 0]) = false := by decide

-- The zero-length padding exception must not apply to a real link.
example : verify (bitEncode (([0], 1) : CarpentersRulerFoldingInstance),
    frames [record 0 0, record 1 0]) = false := by decide

-- Both copies of 2 here have a noncanonical one-bit payload.
example : verify (delimit (delimit [false]) ++ [false],
    frames [record 2 0, record 0 2]) = true := by decide

example : verify ([true], frames [record 0 0]) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.CarpentersRulerFolding
