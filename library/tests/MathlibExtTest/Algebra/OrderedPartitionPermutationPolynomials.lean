/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.OrderedPartitionPermutationPolynomials

/-!
# Tests for ordered partitions into multiples
-/

open Finset MetaMathlibExt

-- The exponent is coprime to 4 and the bound includes totals beyond 21 * 2.
example : 5 ∣ ∑ j ∈ Icc 1 31,
    ∑ ω ∈ (Fintype.piFinset fun _ : Fin 2 => (Icc 1 21).image (3 * ·)).filter
      (fun ω => ∑ i, ω i = j * 4), (∏ i, ω i) ^ 3 := by
  apply prime_dvd_sum_compositions_mul_prod_pow (p := 5) (a := 3) (k := 21) (s := 2)
    (t := 3) <;> decide

-- With exponent 4 the stronger condition holds since 25 divides 100.
example : 5 ∣ ∑ j ∈ Icc 1 227,
    ∑ ω ∈ (Fintype.piFinset fun _ : Fin 3 => (Icc 1 101).image (3 * ·)).filter
      (fun ω => ∑ i, ω i = j * 4), (∏ i, ω i) ^ 4 := by
  apply prime_dvd_sum_compositions_mul_prod_pow (p := 5) (a := 3) (k := 101) (s := 3)
    (t := 4) <;> decide
