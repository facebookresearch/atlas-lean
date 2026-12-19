/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.Enumerative.GarabedianGenocchiFormula
import MathlibExt.NumberTheory.GenocchiBernoulli

open scoped BigOperators
open MetaMathlibExt MathlibExt.NumberTheory.FiniteSumsFibLucasWanted

-- At n = 1 the sole summand is S(0,0) = 1, and G₁ = 1.
example : genocchiNumber 1 / (1 : ℚ) = 1 ∧
    (∑ j ∈ Finset.range 1, (-1 : ℚ) ^ j * (j.factorial : ℚ) / 2 ^ j *
      (Nat.stirlingSecond (1 - 1) j : ℚ)) = 1 := by
  constructor
  · norm_num [genocchiNumber_eq_bernoulli]
  · simp

-- At n = 3 the terms -1/2 and 2/4 cancel, and B₃ = 0.
example : genocchiNumber 3 / (3 : ℚ) = 0 ∧
    (∑ j ∈ Finset.range 3, (-1 : ℚ) ^ j * (j.factorial : ℚ) / 2 ^ j *
      (Nat.stirlingSecond (3 - 1) j : ℚ)) = 0 := by
  constructor
  · rw [genocchiNumber_eq_bernoulli, bernoulli_eq_zero_of_odd (by decide) (by decide), mul_zero,
      zero_div]
  · norm_num [Finset.sum_range_succ, Nat.stirlingSecond, Nat.factorial]

-- At n = 4, B₄ = -1/30 gives G₄ = 1, while the Stirling sum is -1/2 + 6/4 - 6/8.
example : genocchiNumber 4 / (4 : ℚ) = 1 / 4 ∧
    (∑ j ∈ Finset.range 4, (-1 : ℚ) ^ j * (j.factorial : ℚ) / 2 ^ j *
      (Nat.stirlingSecond (4 - 1) j : ℚ)) = 1 / 4 := by
  constructor
  · norm_num [genocchiNumber_eq_bernoulli, bernoulli, bernoulli'_four]
  · norm_num [Finset.sum_range_succ, Nat.stirlingSecond, Nat.factorial]

example : genocchiNumber 4 / (4 : ℚ) =
    ∑ j ∈ Finset.range 4, (-1 : ℚ) ^ j * (j.factorial : ℚ) / 2 ^ j *
      (Nat.stirlingSecond (4 - 1) j : ℚ) :=
  genocchiNumber_div_eq_sum 4 (by decide)
