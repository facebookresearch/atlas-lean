/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianSeparatedRCycles

/-! # Tests for permutations with separated points and uniform cycle length -/

open MetaMathlibExt PowerSeries

variable {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) (L : PowerSeries R)
  (hL0 : constantCoeff L = 0)
  (hL : subst L (exp R) = permExcedanceCycleEGF (IsRCyclePerm 2) x 1)

include hL0 hL

-- No marks and no cycles: only the empty permutation contributes.
example : permExcedanceCycleEGF (fun n σ =>
    (IsRCyclePerm 2 n σ ∧ FirstPointsInDistinctCycles 0 n σ) ∧ cycleQuotientCount σ = 0) x 1 =
    1 := by
  simpa using rCyclePermEGF_firstPoints_cycleCount_iterate_derivative x 2 0 0 le_rfl le_rfl L hL0 hL

-- With both transpositions marked, each contributes one excedance and one unmarked point.
example : (derivative (R := R))^[2] (permExcedanceCycleEGF (fun n σ =>
    (IsRCyclePerm 2 n σ ∧ FirstPointsInDistinctCycles 2 n σ) ∧ cycleQuotientCount σ = 2) x 1) =
    C (x ^ 2) * X ^ 2 := by
  rw [rCyclePermEGF_firstPoints_cycleCount_iterate_derivative x 2 2 2 le_rfl le_rfl L hL0 hL]
  simp [excedanceCount]

-- Marking just one of the two cycles leaves a factor of the logarithm.
example : derivative (permExcedanceCycleEGF (fun n σ =>
    (IsRCyclePerm 2 n σ ∧ FirstPointsInDistinctCycles 1 n σ) ∧ cycleQuotientCount σ = 2) x 1) =
    C x * X * L := by
  simpa [excedanceCount] using
    rCyclePermEGF_firstPoints_cycleCount_iterate_derivative x 2 1 2 le_rfl (by decide) L hL0 hL
