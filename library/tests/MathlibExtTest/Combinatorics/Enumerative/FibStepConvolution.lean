/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.FibStepConvolution

namespace MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted

-- The fourth-order window initially extends past index zero.
example : fibStepSeq 4 5 = [0, 1, 1, 2, 4, 8] := by decide

-- At index zero both sequences contribute their initial zero.
example : ∑ j ∈ Finset.range 1, fibStep 2 j * fibStep 3 (0 - j) = 0 := by
  rw [sum_fib_mul_trib 0]
  decide

-- At index five the shifted difference is 24 - 13.
example : ∑ j ∈ Finset.range 6, fibStep 2 j * fibStep 3 (5 - j) = 11 := by
  rw [sum_fib_mul_trib 5]
  decide

-- At the smallest allowed index the convolution has a single zero term.
example : fibStep 3 2 - fibStep 2 2 = 0 := by
  rw [trib_sub_fib_eq_sum 1 (by decide)]
  decide

-- At index six the convolution includes unequal Fibonacci and tribonacci factors.
example : fibStep 3 7 - fibStep 2 7 = 11 := by
  rw [trib_sub_fib_eq_sum 6 (by decide)]
  decide

-- At the lower endpoint the shifted convolution has just one summand.
example : ∑ j ∈ Finset.range 2, fibStep 2 j * (fibStep 3 (1 - j) - fibStep 4 (1 - j)) = 0 := by
  rw [sum_fib_mul_sub_eq 1 (by decide)]
  decide

-- The first nonzero convolution detects both the sign and the one-place shift.
example : ∑ j ∈ Finset.range 7, fibStep 2 j * (fibStep 3 (6 - j) - fibStep 4 (6 - j)) = -1 := by
  rw [sum_fib_mul_sub_eq 6 (by decide)]
  decide

-- For the next three orders, the shifted sum again starts at index zero.
example : ∑ j ∈ Finset.range 2, fibStep 3 j * (fibStep 4 (1 - j) - fibStep 5 (1 - j)) = 0 := by
  rw [sum_trib_mul_sub_eq 1 (by decide)]
  decide

-- The tetranacci and pentanacci terms first differ at index six.
example : ∑ j ∈ Finset.range 8, fibStep 3 j * (fibStep 4 (7 - j) - fibStep 5 (7 - j)) = -1 := by
  rw [sum_trib_mul_sub_eq 7 (by decide)]
  decide

-- At the lower bound the term three places back is the initial zero.
example : 5 * ∑ j ∈ Finset.range 4, fibStep 6 j * fibStep 2 (3 - j) = 10 := by
  rw [five_mul_sum_fibStep6_mul_fib 3 (by decide)]
  decide

-- At index nine the convolution first uses the six-step value at index eight with nonzero weight.
example : 5 * ∑ j ∈ Finset.range 10, fibStep 6 j * fibStep 2 (9 - j) = 1105 := by
  rw [five_mul_sum_fibStep6_mul_fib 9 (by decide)]
  decide

-- The first factor at the theorem's lower endpoint is the one-step sequence.
example : fibStepSeq 1 4 = [0, 1, 1, 1, 1] := by decide

example :
    PowerSeries.X ^ 3 * fibStepGF 1 * fibStepGF 2 * fibStepGF 3 * fibStepGF 4 =
      PowerSeries.X * fibStepGF 1 * fibStepGF 3 * fibStepGF 4 -
        fibStepGF 2 * fibStepGF 4 + fibStepGF 1 * fibStepGF 4 := by
  simpa only [pow_one] using fibStepGF_quadruple_consecutive (m := 1) (hm := by decide)

-- The triple identity at the smallest allowed step order, where X ^ m reduces to X.
example :
    PowerSeries.X ^ 3 * fibStepGF 1 * fibStepGF 2 * fibStepGF 3 =
      PowerSeries.X * fibStepGF 1 * fibStepGF 3 - fibStepGF 2 + fibStepGF 1 := by
  simpa only [pow_one] using fibStepGF_triple_consecutive (m := 1) (hm := by decide)

-- The Fibonacci, tribonacci and tetranacci specialization has shift five.
example :
    PowerSeries.X ^ 5 * fibStepGF 2 * fibStepGF 3 * fibStepGF 4 =
      PowerSeries.X ^ 2 * fibStepGF 2 * fibStepGF 4 - fibStepGF 3 + fibStepGF 2 :=
  fibStepGF_triple_consecutive (m := 2) (hm := by decide)

-- Unequal gaps exercise both geometric factors: at degree twelve the product contributes
-- 24, the two corrections subtract 3 and 1, and their cross term has not yet started.
open PowerSeries in
example : coeff 12
    (X ^ 2 * (1 - X) * (1 - X ^ 2) * fibStepGF 2 * fibStepGF 7 -
      (1 - X) ^ 2 * (fibStepGF 4 - fibStepGF 2)) = 20 := by
  have h := congrArg (coeff 12) (fibStepGF_triple_identity 2 2 3 (by decide) (by decide)
    (by decide))
  rw [← h]
  change coeff (6 + 6)
    (X ^ 6 * (1 - X ^ 2) * (1 - X ^ 3) * fibStepGF 2 * fibStepGF 4 * fibStepGF 7) = 20
  simp only [mul_assoc]
  rw [coeff_X_pow_mul]
  simp only [sub_mul, mul_sub, one_mul, map_sub, coeff_X_pow_mul']
  simp only [coeff_mul, fibStepGF, coeff_mk]
  decide +kernel

-- At the left endpoint the six-term Fibonacci window sums to 12.
example : ∑ k ∈ Finset.range 6, fibStep 2 k = 12 := by
  have h := sum_fibStep_window 2 0 (by decide)
  rw [show (∑ k ∈ Finset.range (2 * 2 + 2), fibStep 2 (0 + k)) =
    (∑ k ∈ Finset.range 6, fibStep 2 k) from rfl] at h
  rw [h]
  decide

-- A shifted window of eight tribonacci terms sums to 176.
example : ∑ k ∈ Finset.range 8, fibStep 3 (2 + k) = 176 := by
  rw [show (8 : ℕ) = 2 * 3 + 2 from rfl, sum_fibStep_window 3 2 (by decide)]
  decide

-- At the smallest order and index, the common convolution value is zero.
example : ∑ j ∈ Finset.range 2, fibStep 1 j * (fibStep 3 (1 - j) - fibStep 2 (1 - j)) = 0 := by
  rw [sum_fibStep_sub_eq 3 1 (by decide) (by decide)]
  decide

-- The 4-, 5- and 6-step sequences give a nonzero value, testing the sign and shift.
example : ∑ j ∈ Finset.range 11, fibStep 4 j * (fibStep 6 (10 - j) - fibStep 5 (10 - j)) = 9 := by
  rw [sum_fibStep_sub_eq 6 10 (by decide) (by decide)]
  decide

-- At the threshold `n = m`, the convolution and the difference are both zero.
example : fibStep 3 2 - fibStep 2 2 = 0 := by
  rw [← sum_fibStep_mul_succ 2 2 (by decide) (by decide)]
  decide

-- The four- and five-step sequences already differ at degree eight.
example : fibStep 5 8 - fibStep 4 8 = 5 := by
  rw [← sum_fibStep_mul_succ 4 8 (by decide) (by decide)]
  decide

end MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted
