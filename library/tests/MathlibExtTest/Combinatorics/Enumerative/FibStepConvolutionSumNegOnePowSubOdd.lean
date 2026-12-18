/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.FibStepConvolutionSumNegOnePowSubOdd

open MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted

namespace MathlibExtTest.Combinatorics.Enumerative.FibStepConvolutionSumNegOnePowSubOdd

-- At `m = 1` and `n = 4` the tribonacci and one-step numbers first differ at index `3`
-- (`2 - 1 = 1`), and the alternating sum is `1`; the right-hand side is
-- `F⁽³⁾₁ F⁽¹⁾₁ + F⁽³⁾₂ F⁽¹⁾₀ = 1`.
example : ∑ j ∈ Finset.range 4, (-1 : ℤ) ^ (j + 1) *
    (fibStep (2 * 1 + 1) j - fibStep (2 * 1 - 1) j) = 1 := by decide

example : ∑ j ∈ Finset.range 4, (-1 : ℤ) ^ (j + 1) *
    (fibStep (2 * 1 + 1) j - fibStep (2 * 1 - 1) j) =
    (-1 : ℤ) ^ 4 * ∑ j ∈ Finset.range (4 - 2 * 1 + 1),
      fibStep (2 * 1 + 1) j * fibStep (2 * 1 - 1) (4 - 2 * 1 - j) :=
  sum_neg_one_pow_sub_odd 1 4 le_rfl (by norm_num)

-- At `n = 2m` both sides vanish.
example : ∑ j ∈ Finset.range 2, (-1 : ℤ) ^ (j + 1) *
    (fibStep (2 * 1 + 1) j - fibStep (2 * 1 - 1) j) = 0 := by decide

end MathlibExtTest.Combinatorics.Enumerative.FibStepConvolutionSumNegOnePowSubOdd
