/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Additive.AdditiveComplementPowers
import Mathlib.Tactic.NormNum

/-! # Additive complements of the 256-th powers: the numerical parameters

The count of surface points uses the cube of monomials `x ^ i y ^ j z ^ l` with `i, j, l < 256`,
whose total degree is `D = 6417285120`, and the weight bound `e = τ s - τ (τ + 1) (τ + 2) / 6`
for `s = 256 ^ 3` monomials and `τ = 5792`. The resulting exponent is below one, which is what
makes the count sublinear.
-/

namespace MathlibExtTest.AdditiveComplementPowers

open MathlibExt.Combinatorics.ErdosProblem477Wanted

example : conjecture := conjecture_holds

-- The total degree of the cube of monomials.
example : 3 * (256 * 256) * (256 * 255) / 2 = 6417285120 := by norm_num

-- The weight bound for `256 ^ 3` distinct exponent pairs with `τ = 5792`.
example : 5792 * 256 ^ 3 - 5792 * 5793 * 5794 / 6 = 64772567328 := by norm_num

-- The final exponent of the count, `(2/3 + 3 D / e) · 256 / 255`, is below one.
example : ((2 : ℚ) / 3 + 3 * 6417285120 / 64772567328) * 256 / 255 < 1 := by norm_num

end MathlibExtTest.AdditiveComplementPowers
