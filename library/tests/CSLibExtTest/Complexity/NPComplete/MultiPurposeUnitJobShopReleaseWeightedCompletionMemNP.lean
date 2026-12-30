/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MultiPurposeUnitJobShopReleaseWeightedCompletionMemNP

/-!
# Tests for the two-machine multipurpose unit job shop with release dates in NP
-/

namespace CSLibExtTest.Complexity.NPComplete.MultiPurposeUnitJobShopReleaseWeightedCompletionMemNP

open MetaMathlibExt.Complexity.NPComplete.MultiPurposeUnitJobShopReleaseWeightedCompletion

example : multiPurposeUnitJobShopReleaseWeightedCompletionDec ∈ Cslib.Complexity.NP :=
  multiPurposeUnitJobShopReleaseWeightedCompletion_mem_NP

-- Job `0` has one operation that may run on either machine; job `1` has an operation on
-- machine `1` and then one on machine `2`. The release dates are `0` and `1`, the weights `1`
-- and `2`, and `m` and `K` are the number of machines and the bound.
local notation "shop" m:max K:max =>
  (((m, [[(1, [1, 2])], [(1, [1]), (1, [2])]], K), [(0, 1), (1, 2)]) :
    MultiPurposeUnitJobShopReleaseWeightedCompletionInstance)

-- Only the table is needed as a certificate. Recompute each sample's indices and rows
-- (completion times and suffix costs, then a closing zero) from the instance and table.
private def runSample (i : MultiPurposeUnitJobShopReleaseWeightedCompletionInstance) (T : Table) :
    Bool × List ℕ × List (ℕ × ℕ) :=
  let js := List.range i.1.2.1.length
  let costs := js.map fun j => (i.2.getD j (0, 0)).2 * completion i T j
  let rows := js.map fun j => (completion i T j, (costs.drop j).sum)
  (check i T, js ++ [js.length], rows ++ [(0, 0)])

-- Job `0` runs on machine `2` at time `0` and job `1` at times `1` and `2`, so the jobs complete
-- at `1` and `3` and the total weighted completion time is `1 · 1 + 2 · 3 = 7`.
example : runSample (shop 2 7) [[(2, 0)], [(1, 1), (2, 2)]] =
    (true, [0, 1, 2], [(1, 7), (3, 6), (0, 0)]) := by decide +kernel

-- The same certificate exceeds the bound `6`.
example : runSample (shop 2 6) [[(2, 0)], [(1, 1), (2, 2)]] =
    (false, [0, 1, 2], [(1, 7), (3, 6), (0, 0)]) := by decide +kernel

-- Moving job `0` to machine `1` at time `1` overlaps the first operation of job `1`.
example : runSample (shop 2 10) [[(1, 1)], [(1, 1), (2, 2)]] =
    (false, [0, 1, 2], [(2, 8), (3, 6), (0, 0)]) := by decide +kernel

-- Starting job `1` at time `0` violates its release date.
example : runSample (shop 2 7) [[(2, 0)], [(1, 0), (2, 1)]] =
    (false, [0, 1, 2], [(1, 5), (2, 4), (0, 0)]) := by decide +kernel

-- An instance with three machines is malformed.
example : runSample (shop 3 7) [[(2, 0)], [(1, 1), (2, 2)]] =
    (false, [0, 1, 2], [(1, 7), (3, 6), (0, 0)]) := by decide +kernel

-- Different machines do not allow the two operations of a job to start together.
example : check (shop 2 7) [[(2, 0)], [(1, 1), (2, 1)]] = false := by decide +kernel

-- A missing entry cannot supply an eligible machine.
example : check (shop 2 7) [[], [(1, 1), (2, 2)]] = false := by decide +kernel

-- The empty bit string encodes no instance.
example : multiPurposeUnitJobShopReleaseWeightedCompletionDec [] = false := by rfl

end CSLibExtTest.Complexity.NPComplete.MultiPurposeUnitJobShopReleaseWeightedCompletionMemNP
