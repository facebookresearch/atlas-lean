/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianRMinusAssociatedPermEGFFirstPointsQIterateDerivative

/-!
# Tests for derivatives with separated first points

For involutions with two distinguished points, both cycles can be fixed points
or transpositions. At the lower cutoff only fixed points remain.
-/

open MetaMathlibExt

example :
    (PowerSeries.derivative (R := ℚ))^[2]
        (permExcedanceCycleEGF
          (fun n σ => IsRMinusAssociatedCyclePerm 2 n σ ∧ FirstPointsInDistinctCycles 2 n σ)
          (2 : ℚ) 3) =
      PowerSeries.C (9 : ℚ) * (1 + PowerSeries.C (2 : ℚ) * PowerSeries.X) ^ 2 *
        PowerSeries.subst (PowerSeries.C (3 : ℚ) * (PowerSeries.X + PowerSeries.X ^ 2))
          (PowerSeries.exp ℚ) := by
  have hL : PowerSeries.subst (PowerSeries.X + PowerSeries.X ^ 2) (PowerSeries.exp ℚ) =
      permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm 2) (2 : ℚ) 1 := by
    have h := rMinusAssociatedPermEGF_eq_exp (2 : ℚ) 2 (by decide)
    norm_num [excedanceCount, Nat.factorial, smul_eq_mul] at h
    simp only [← map_mul] at h
    norm_num at h
    exact h.symm
  have h := rMinusAssociatedPermEGF_firstPoints_q_iterate_derivative
    (2 : ℚ) 3 2 2 (by decide) (PowerSeries.X + PowerSeries.X ^ 2) (by simp) hL
  norm_num [excedanceCount, Nat.factorial, smul_eq_mul] at h ⊢
  exact h

example {R : Type*} [CommRing R] [Algebra ℚ R] (x q : R) (s : ℕ) (L : PowerSeries R)
    (h0 : PowerSeries.constantCoeff L = 0)
    (hL : PowerSeries.subst L (PowerSeries.exp R) =
      permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm 1) x 1) :
    (PowerSeries.derivative (R := R))^[s]
        (permExcedanceCycleEGF
          (fun n σ => IsRMinusAssociatedCyclePerm 1 n σ ∧ FirstPointsInDistinctCycles s n σ)
          x q) =
      PowerSeries.C (q ^ s) * PowerSeries.subst (PowerSeries.C q * L) (PowerSeries.exp R) := by
  simpa using rMinusAssociatedPermEGF_firstPoints_q_iterate_derivative x q 1 s le_rfl L h0 hL
