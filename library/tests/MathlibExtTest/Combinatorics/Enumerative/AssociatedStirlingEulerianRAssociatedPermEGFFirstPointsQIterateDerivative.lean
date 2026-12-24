/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianRAssociatedPermEGFFirstPointsQIterateDerivative

/-!
# Two marked points in derangements

Eliminate the exponential using the unmarked case and simplify the Eulerian truncation.
-/

namespace MetaMathlibExt

example {R : Type*} [CommRing R] [Algebra ℚ R] (x q : R) (L : PowerSeries R)
    (hL0 : PowerSeries.constantCoeff L = 0)
    (hL : PowerSeries.subst L (PowerSeries.exp R) =
      permExcedanceCycleEGF (IsRAssociatedCyclePerm 1) x 1) :
    (PowerSeries.derivative (R := R))^[2]
        (permExcedanceCycleEGF
          (fun n σ => IsRAssociatedCyclePerm 1 n σ ∧ FirstPointsInDistinctCycles 2 n σ) x q) =
      PowerSeries.C ((q * x) ^ 2) *
        (permExcedanceCycleEGF (fun _ _ => True) x 1 - 1) ^ 2 *
        permExcedanceCycleEGF (IsRAssociatedCyclePerm 1) x q := by
  have hzero := rAssociatedPermEGF_firstPoints_q_iterate_derivative x q 1 0 le_rfl L hL0 hL
  have he : permExcedanceCycleEGF (IsRAssociatedCyclePerm 1) x q =
      PowerSeries.subst (PowerSeries.C q * L) (PowerSeries.exp R) := by
    simp only [Function.iterate_zero_apply, pow_zero, mul_one, map_one, one_mul] at hzero
    rw [← hzero]
    apply PowerSeries.ext
    intro n
    rw [coeff_permExcedanceCycleEGF, coeff_permExcedanceCycleEGF]
    simp [FirstPointsInDistinctCycles]
  rw [rAssociatedPermEGF_firstPoints_q_iterate_derivative x q 1 2 le_rfl L hL0 hL, he]
  simp [excedanceCount, mul_pow]

end MetaMathlibExt
