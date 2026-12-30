/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.PartialOrderDimensionHeightOneMemNP

/-! # Tests for NP membership of height-one partial order dimension -/

namespace CSLibExtTest.Complexity.NPComplete.PartialOrderDimensionHeightOneMemNP

open MetaMathlibExt.BitstringEncoding (bitEncode)
open MetaMathlibExt.Complexity.NPComplete.PartialOrderDimensionHeightOne

example (K : ℕ) (hK : 4 ≤ K) : partialOrderDimensionHeightOneDec K ∈ Cslib.Complexity.NP :=
  partialOrderDimensionHeightOne_mem_NP K hK

-- An antichain and two arcs with a common target both pass the height restriction.
example : heightCheck (bitEncode [[false, false], [false, false]]) = true := by decide

example : heightCheck (bitEncode
    [[false, true, false], [false, false, false], [false, true, false]]) = true := by decide

-- Adding the arc 2 → 0 gives the transitively closed chain 2 → 0 → 1.
example : heightCheck (bitEncode
    [[false, true, false], [false, false, false], [true, true, false]]) = false := by decide

-- A short row cannot skip a column; a truncated frame cannot encode a matrix.
example : heightCheck (bitEncode [[false, false], [false]]) = false := by decide
example : heightCheck [true] = false := by decide

end CSLibExtTest.Complexity.NPComplete.PartialOrderDimensionHeightOneMemNP
