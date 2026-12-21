/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.KFibonacciLagrangeInversion
import Mathlib.Tactic.NormNum

/-!
# Tests for the difference binomial series

The golden ratio cases at indices zero and four exercise negative powers and a
nonzero binomial coefficient with negative upper index. Both series include the
special zeroth term and the positive-index branch.
-/

namespace MathlibExtTest.NumberTheory.KFibonacciLagrangeInversion

private lemma golden_root :
    Real.goldenRatio ^ 2 = ∑ i ∈ Finset.range 2, Real.goldenRatio ^ i := by
  simp [Finset.sum_range_succ, Real.goldenRatio_sq, add_comm]

example : HasSum (fun ℓ : ℕ => (1 / 4 : ℝ) *
    ((Ring.choose (3 * ℓ : ℤ) ℓ -
      (if ℓ = 0 then 0 else Ring.choose (3 * ℓ : ℤ) (ℓ - 1)) : ℤ) : ℝ) / 2 ^ (3 * ℓ))
    ((Real.goldenRatio - 1) / (3 * Real.goldenRatio - 4) * Real.goldenRatio⁻¹) := by
  convert MetaMathlibExt.hasSum_binomial_series_kFibonacci_asymptotic
    2 0 (by decide) (by decide) Real.goldenRatio Real.goldenRatio_pos golden_root using 1 <;> norm_num

example : HasSum (fun ℓ : ℕ => (4 : ℝ) *
    ((Ring.choose ((3 * ℓ : ℕ) - (4 : ℤ)) ℓ -
      (if ℓ = 0 then 0 else Ring.choose ((3 * ℓ : ℕ) - (4 : ℤ)) (ℓ - 1)) : ℤ) : ℝ) /
      2 ^ (3 * ℓ))
    ((Real.goldenRatio - 1) / (3 * Real.goldenRatio - 4) * Real.goldenRatio ^ 3) := by
  convert MetaMathlibExt.hasSum_binomial_series_kFibonacci_asymptotic
    2 4 (by decide) (by decide) Real.goldenRatio Real.goldenRatio_pos golden_root using 1 <;> norm_num

end MathlibExtTest.NumberTheory.KFibonacciLagrangeInversion
