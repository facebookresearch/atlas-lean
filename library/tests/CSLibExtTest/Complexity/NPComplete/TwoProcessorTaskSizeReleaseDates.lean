/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TwoProcessorTaskSizeReleaseDates

/-! # Two-processor task sizes and release dates: reduction and encoding boundaries -/

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.TwoProcessorTaskSizeReleaseDates

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec
    twoProcessorTaskSizeReleaseDatesDec :=
  satDec_polyManyOneRed_twoProcessorTaskSizeReleaseDates

-- The empty list is a valid instance, unlike a truncated frame.
example : reduceFromPartition [] =
    bitEncode (([], 0) : TwoProcessorTaskSizeReleaseDatesInstance) := by decide

example : twoProcessorTaskSizeReleaseDatesDec (reduceFromPartition [true]) = false := rfl

-- An odd total stays exact; zero entries and repeated entries keep their positions.
example : reduceFromPartition (bitEncode ([1, 0, 1, 3] : List ℕ)) =
    bitEncode (([(2, 1, 0), (0, 1, 0), (2, 1, 0), (6, 1, 0)], 5) :
      TwoProcessorTaskSizeReleaseDatesInstance) := by decide

-- The noncanonical one-bit payload `[false]` decodes as `2`, not `0`.
example : reduceFromPartition (delimit [false]) =
    bitEncode (([(4, 1, 0)], 2) : TwoProcessorTaskSizeReleaseDatesInstance) := by decide

#print axioms satDec_polyManyOneRed_twoProcessorTaskSizeReleaseDates
