/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.UnitOpenShopDelaysWeightedMemNP

/-! # Tests for weighted open-shop certificates -/

namespace MetaMathlibExt.Complexity.NPComplete.UnitOpenShopDelaysWeighted

open MetaMathlibExt.BitstringEncoding Computability
open UnitFlowShopDelaysWeighted (UnitFlowShopDelaysWeightedInstance)

example : unitOpenShopDelaysWeightedDec ∈ Cslib.Complexity.NP :=
  unitOpenShopDelaysWeighted_mem_NP

private def input (js : List (ℕ × ℕ)) (K : ℕ) :=
  bitEncode ((js, K) : UnitFlowShopDelaysWeightedInstance)

example : verify (input [] 0, []) = true := by decide
example : verify ([true], []) = false := by decide

-- Machine 1 goes first. The two lines of the table certify 3 * 2 via 1 * 2.
private def sample (n S p : ℕ) :=
  put n (put 2 (put 0 (put 1 (put S (rows [put 3 (encodeNat p), put 1 (encodeNat 2)])))))

example : verify (input [(1, 3)] 9, rows [sample 1 9 6]) = true := by decide
example : verify (input [(1, 3)] 8, rows [sample 1 9 6]) = false := by decide
-- A false partial product would bring the cost within budget.
example : verify (input [(1, 3)] 8, rows [sample 1 8 5]) = false := by decide
-- Increasing the delay makes the same starts illegal.
example : verify (input [(2, 3)] 9, rows [sample 1 9 6]) = false := by decide
-- Equal starts cannot be reused by two positive-weight jobs.
example : verify (input [(1, 3), (1, 3)] 18, rows [sample 2 18 6, sample 1 9 6]) = false := by
  decide +kernel
-- An uncharged job needs just a label, even when its delay exceeds the whole budget.
example : verify (input [(1, 3), (100, 0)] 9, rows [sample 2 9 6, put 1 []]) = true := by
  decide

end MetaMathlibExt.Complexity.NPComplete.UnitOpenShopDelaysWeighted
