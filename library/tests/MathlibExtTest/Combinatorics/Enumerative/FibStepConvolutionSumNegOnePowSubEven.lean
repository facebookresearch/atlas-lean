/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.FibStepConvolutionSumNegOnePowSubEven

open MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted

namespace MathlibExtTest.Combinatorics.Enumerative.FibStepConvolutionSumNegOnePowSubEven

-- At `m = 2` and `n = 5` the tetranacci and Fibonacci numbers differ first at index `4`, so the
-- alternating sum is `T₄ - F₄ = 4 - 3 = 1`; the right-hand side is `F⁽⁴⁾₁ F⁽²⁾₁ + F⁽⁴⁾₂ F⁽²⁾₀ = 1`.
example : ∑ j ∈ Finset.range 5, (-1 : ℤ) ^ j * (fibStep (2 * 2) j - fibStep (2 * 2 - 2) j) = 1 := by
  decide

example : ∑ j ∈ Finset.range 5, (-1 : ℤ) ^ j * (fibStep (2 * 2) j - fibStep (2 * 2 - 2) j) =
    (-1 : ℤ) ^ (5 + 1) * ∑ j ∈ Finset.range (5 - 2 * 2 + 2),
      fibStep (2 * 2) j * fibStep (2 * 2 - 2) (5 - 2 * 2 + 1 - j) :=
  sum_neg_one_pow_sub_even 2 5 le_rfl (by norm_num)

-- The boundary case `n = 2m - 1`, where both sides vanish.
example : ∑ j ∈ Finset.range 3, (-1 : ℤ) ^ j * (fibStep (2 * 2) j - fibStep (2 * 2 - 2) j) = 0 := by
  rw [sum_neg_one_pow_sub_even 2 3 le_rfl (by norm_num)]
  decide

end MathlibExtTest.Combinatorics.Enumerative.FibStepConvolutionSumNegOnePowSubEven
