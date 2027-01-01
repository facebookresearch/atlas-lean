/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoProcessorUnitNoWaitJobShopChainsCompletionTimeHardness

/-!
# Tests for the no-wait job-shop total completion time reduction
-/

open MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitNoWaitJobShopChainsCompletionTime

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec
    twoProcessorUnitNoWaitJobShopChainsCompletionTimeDec :=
  satDec_polyManyOneRed_twoProcessorUnitNoWaitJobShopChainsCompletionTime

-- No items: the clock alone has one task and the bound is positive.
example : (BinClock.mk [] 0).shop = ((2, [[(1, 2)]], 1), []) := by decide

-- For a triple of zeroes, the first item's job is nonempty, with two operations.
example : (BinClock.mk [0, 0, 0] 0).job (BinClock.mk [0, 0, 0] 0).ticks =
    [(1, 1), (1, 2)] := by decide

-- The adjacent slots at a bin boundary leave the same processor free.
example : let p := BinClock.mk [0, 0, 0, 0, 0, 0] 0
    p.clock (p.stride - 1) = p.clock p.stride := by decide

-- Failure of the total or cardinality check invalidates the bound.
example : (BinClock.mk [1, 1, 1] 4).shop.1.2.2 = 0 := by decide
example : (BinClock.mk [0] 0).shop.1.2.2 = 0 := by decide

#print axioms BinClock.partition_iff
#print axioms BinClock.shop_wf
#print axioms BinClock.shop_iff
#print axioms BinClock.fits_of_runs
#print axioms BinClock.runs_of_fits
#print axioms poly_shop
#print axioms satDec_polyManyOneRed_twoProcessorUnitNoWaitJobShopChainsCompletionTime
