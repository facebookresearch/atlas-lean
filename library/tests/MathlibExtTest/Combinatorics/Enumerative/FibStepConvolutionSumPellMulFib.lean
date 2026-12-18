/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.FibStepConvolutionSumPellMulFib

open MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted

namespace MathlibExtTest.Combinatorics.Enumerative.FibStepConvolutionSumPellMulFib

-- At `n = 4` the convolution is `p₁F₃ + p₂F₂ + p₃F₁ = 2 + 2 + 5 = 9`, and `p₄ - F₄ = 12 - 3`.
example : ∑ j ∈ Finset.range (4 + 1),
    (MetaMathlibExt.pellNumber j : ℤ) * fibStep 2 (4 - j) = 9 := by
  rw [sum_pell_mul_fib 4]
  decide

-- The convolution vanishes at `n = 1`, where `p₁ = F₁ = 1`.
example : ∑ j ∈ Finset.range (1 + 1),
    (MetaMathlibExt.pellNumber j : ℤ) * fibStep 2 (1 - j) = 0 := by
  rw [sum_pell_mul_fib 1]
  decide

end MathlibExtTest.Combinatorics.Enumerative.FibStepConvolutionSumPellMulFib
