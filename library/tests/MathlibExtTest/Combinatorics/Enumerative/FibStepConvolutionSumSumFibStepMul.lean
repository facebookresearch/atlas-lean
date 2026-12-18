/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.FibStepConvolutionSumSumFibStepMul

open MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted

namespace MathlibExtTest.Combinatorics.Enumerative.FibStepConvolutionSumSumFibStepMul

-- With `p = 1` there is a single inner sum: the convolution of the `m`-step and `(m + 1)`-step
-- numbers.
example (m n : ℕ) (hm : 1 ≤ m) (hn : m ≤ n) :
    ∑ j ∈ Finset.range (n - m + 1), fibStep m j * fibStep (m + 1) (n - m - j) =
      fibStep (m + 1) n - fibStep m n := by
  simpa using sum_sum_fibStep_mul m 1 n hm hn

-- The Fibonacci and tetranacci numbers at `n = 6`: `F⁽⁴⁾₆ - F⁽²⁾₆ = 15 - 8 = 7`.
example : fibStep 4 6 - fibStep 2 6 = 7 := by decide

-- The iterated sums at `m = 2`, `p = 2`, `n = 6`, summed out: `(F * Q)₄ + (F * Q)₃ = 7`.
example :
    ∑ k ∈ Finset.range 2, ∑ j ∈ Finset.range (6 - 2 - k + 1),
        fibStep 2 j * fibStep (2 + 2) (6 - 2 - k - j) = 7 := by
  rw [sum_sum_fibStep_mul 2 2 6 (by norm_num) (by norm_num)]
  decide

end MathlibExtTest.Combinatorics.Enumerative.FibStepConvolutionSumSumFibStepMul
