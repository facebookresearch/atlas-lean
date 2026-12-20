/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.FibStepConvolutionSumTribMulTetraEq

open MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted

namespace MathlibExtTest.Combinatorics.Enumerative.FibStepConvolutionSumTribMulTetraEq

-- At `n = 0` both sides are `1`: the convolution is `T₀Q₂ + T₁Q₁ + T₂Q₀ = 1` and the weighted
-- sum is `2⁰ (T₁ - Q₀) = 1`.
example : ∑ j ∈ Finset.range 3, fibStep 3 j * fibStep 4 (2 - j) = 1 := by
  rw [sum_trib_mul_tetra_eq 0]
  decide

-- With `Q_{n-j}` in place of `Q_{n+2-j}`, the left side at `n = 0` would be `0` instead.
example : ∑ j ∈ Finset.range 3, fibStep 3 j * fibStep 4 (0 - j) = 0 := by
  decide

-- At `n = 5` the weighted sum is `5 + 2·3 + 4·2 + 8·1 + 16·0 + 32·1 = 59`, which is `Q₁₀ - T₁₀`.
example : ∑ j ∈ Finset.range 8, fibStep 3 j * fibStep 4 (7 - j) = 59 := by
  rw [sum_trib_mul_tetra_eq 5]
  decide

example (n : ℕ) :
    ∑ j ∈ Finset.range (n + 3), fibStep 3 j * fibStep 4 (n + 2 - j) =
      ∑ j ∈ Finset.range (n + 1), 2 ^ j * (fibStep 3 (n + 1 - j) - fibStep 4 (n - j)) :=
  sum_trib_mul_tetra_eq n

end MathlibExtTest.Combinatorics.Enumerative.FibStepConvolutionSumTribMulTetraEq
