/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoProcessorFlowShopMaximumLatenessMemNP

/-! # Tests for the two-processor flow-shop maximum lateness verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorFlowShopMaximumLateness

open MetaMathlibExt.BitstringEncoding

example : twoProcessorFlowShopMaximumLatenessDec ∈ Cslib.Complexity.NP :=
  twoProcessorFlowShopMaximumLateness_mem_NP

-- Two identical jobs, each due at time 4, with lateness at most -1.
private def jobs : TwoProcessorFlowShopMaximumLatenessInstance :=
  ([(1, 1, 4), (1, 1, 4)], (0, 1))

private def early : Row := (1, (0, 1), (1, 2), (3, 4))
private def later : Row := (2, (1, 2), (2, 3), (4, 4))

-- The second job starts each operation exactly when the first one ends.
example : verify (bitEncode jobs, bitEncode [early, later]) = true := by
  rw [verify_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- Repeated tags cannot hide a collision, nor can distinct tags excuse it.
example : check jobs [early, early] = false := by decide
example : check jobs [early, (2, early.2)] = false := by decide

-- One row is missing, or the claimed left side omits the negative offset.
example : check jobs [early] = false := by decide
example : check jobs [early, (2, (1, 2), (2, 3), (3, 4))] = false := by decide

-- No jobs, arbitrary negative bound, and an empty certificate.
example : verify (bitEncode (([], (0, 7)) : TwoProcessorFlowShopMaximumLatenessInstance), []) =
    true := by decide

-- A noncanonical first duration `[false]` decodes as 2. The second operation takes no time.
example : verify (delimit (delimit (delimit [false] ++ bitEncode ((0, 2) : Times))) ++
    bitEncode ((0, 0) : Times), bitEncode ([(1, (0, 2), (2, 2), (2, 2))] : List Row)) =
    true := by decide

-- Reject truncation on either side.
example : verify ([true], []) = false := by decide
example : verify (bitEncode jobs, [true]) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorFlowShopMaximumLateness
