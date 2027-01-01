/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.SymbolicDynamics.BinaryDigitMetric
import Mathlib.Tactic.NormNum

/-! # Exact examples for the weighted binary itinerary metric -/

namespace SymbolicDynamics.BinaryDigitMetric

open MathlibExt.Dynamics.Ergodic.BernoulliShift (shift shift_apply)

private def zeroDigits : Itinerary := fun _ ↦ 0

private def singleOne (k : ℕ) : Itinerary := fun j ↦ if j = k then 1 else 0

private def tailOnes (n : ℕ) : Itinerary := fun j ↦ if n ≤ j then 1 else 0

private theorem distance_singleOne (k : ℕ) :
    weightedDistance zeroDigits (singleOne k) = (2 : ℝ)⁻¹ ^ k := by
  unfold weightedDistance
  rw [tsum_eq_single k]
  · simp [zeroDigits, singleOne]
  · intro j hj
    simp [zeroDigits, singleOne, hj]

-- The digit at index zero has weight one, not one half.
example : weightedDistance zeroDigits (singleOne 0) = 1 := by
  simpa using distance_singleOne 0

example : weightedDistance zeroDigits (singleOne 3) = 1 / 8 := by
  rw [distance_singleOne]
  norm_num

-- Agreement through digit two can saturate the source's upper bound.
example : weightedDistance zeroDigits (tailOnes 3) = 1 / 4 := by
  calc
    weightedDistance zeroDigits (tailOnes 3) = ∑' j : ℕ, if 3 ≤ j then (2 : ℝ)⁻¹ ^ j else 0 := by
      unfold weightedDistance
      refine tsum_congr fun j ↦ ?_
      by_cases h : 3 ≤ j <;> simp [zeroDigits, tailOnes, h]
    _ = 1 / 4 := by rw [tsum_geometric_inv_two_ge]; norm_num

-- This distance is two, not the first-difference ultrametric's value one.
example : weightedDistance zeroDigits (fun _ ↦ 1) = 2 := by
  simpa [weightedDistance, zeroDigits] using tsum_geometric_inv_two

attribute [local instance] SymbolicDynamics.BinaryDigitMetric.metricSpace

-- The factor two is attained when the first differing digit is at index one.
example : dist (shift zeroDigits) (shift (singleOne 1)) =
    2 * dist zeroDigits (singleOne 1) := by
  have hz : shift zeroDigits = zeroDigits := by
    funext j
    simp [shift_apply, zeroDigits]
  have hs : shift (singleOne 1) = singleOne 0 := by
    funext j
    simp [shift_apply, singleOne]
  rw [hz, hs, dist_eq_weightedDistance, dist_eq_weightedDistance, distance_singleOne,
    distance_singleOne]
  norm_num

example : Continuous (shift : Itinerary → Itinerary) := lipschitzWith_shift.continuous

end SymbolicDynamics.BinaryDigitMetric
