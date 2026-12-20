/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.QuotientCutMemNP

/-! # QUOTIENT CUT certificate checks -/

namespace MetaMathlibExt.Complexity.NPComplete.QuotientCut

open MetaMathlibExt.BitstringEncoding

private def accepts (i : QuotientCutInstance) (c : Cert) : Bool :=
  verify (bitEncode i, bitEncode c)

private def tags : Cert := [(true, 2), (false, 1), (false, 3)]

-- Only the first two edges cross. Their total cost is exactly three times the smaller weight.
example : accepts (3, [2, 1, 3], [(0, 1, 2), (2, 0, 4), (1, 2, 99)], 3) tags = true := by
  decide

-- A cost of seven fails even though truncating 7 / 2 to an integer would give three.
example : accepts (3, [2, 1, 3], [(0, 1, 7)], 3) tags = false := by decide

-- Zero cost cannot compensate for a zero denominator.
example : accepts (2, [0, 2], [], 1) [(true, 0), (false, 2)] = false := by decide

-- Each weight must match the input at its own position, not just in total.
example : accepts (3, [1, 2, 3], [], 1) tags = false := by decide

-- The same unordered pair cannot occur twice, even with reversed ends or different costs.
example : accepts (3, [2, 1, 3], [(0, 1, 1), (1, 0, 2)], 3) tags = false := by decide
example : accepts (3, [2, 1, 3], [(0, 1, 1), (0, 1, 1)], 3) tags = false := by decide

-- The noncanonical one-bit payload `false` also decodes to the vertex count two.
example : verify (delimit [false] ++ bitEncode (([1, 1], [], 1) : List ℕ × List Edge × ℕ),
    bitEncode ([(true, 1), (false, 1)] : Cert)) = true := by decide

-- Malformed instance and certificate frames are rejected before the arithmetic checks.
example : verify ([true], bitEncode tags) = false := by decide
example : verify (bitEncode ((3, [2, 1, 3], [], 1) : QuotientCutInstance), [true]) = false := by
  decide

end MetaMathlibExt.Complexity.NPComplete.QuotientCut
