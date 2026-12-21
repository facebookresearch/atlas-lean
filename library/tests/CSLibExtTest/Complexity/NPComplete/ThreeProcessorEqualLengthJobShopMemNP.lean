/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ThreeProcessorEqualLengthJobShopMemNP

/-!
# Tests for the three-processor equal-length job-shop verifier
-/

namespace CSLibExtTest.Complexity.NPComplete.ThreeProcessorEqualLengthJobShopMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.JobShopScheduling
open MetaMathlibExt.Complexity.NPComplete.ThreeProcessorEqualLengthJobShop

example : threeProcessorEqualLengthJobShopDec ∈ Cslib.Complexity.NP :=
  threeProcessorEqualLengthJobShop_mem_NP

private def accepts (i : JobShopSchedulingInstance) (r : List ℕ) (w : List (List (ℕ × ℕ))) : Bool :=
  verify (bitEncode i, bitEncode (r, w))

-- The second task may start on another processor as soon as the first one finishes.
private abbrev chain : JobShopSchedulingInstance := (3, [[(2, 1), (2, 3)]], 4)

example : accepts chain [0, 1, 2] [[(0, 2), (2, 4)]] = true := by decide +kernel

example : accepts chain [0, 1, 2] [[(0, 2), (1, 3)]] = false := by decide +kernel

-- Omitting position zero must not hide a broken precedence constraint.
example : accepts chain [1, 2] [[(0, 2), (1, 3)]] = false := by decide +kernel

-- Even zero-duration tasks on one machine must have distinct start times.
private abbrev twins : JobShopSchedulingInstance := (3, [[(0, 1)], [(0, 1)]], 1)

example : accepts twins [0, 1, 2] [[(0, 0)], [(0, 0)]] = false := by decide +kernel

example : accepts twins [0, 1, 2] [[(0, 0)], [(1, 1)]] = true := by decide +kernel

-- No jobs is permitted, but a job cannot be empty.
example : accepts (3, [], 1) [0] [] = true := by decide +kernel

example : accepts (3, [[]], 1) [0, 1] [[]] = false := by decide +kernel

example : verify ([true], []) = false := by decide +kernel

end CSLibExtTest.Complexity.NPComplete.ThreeProcessorEqualLengthJobShopMemNP
