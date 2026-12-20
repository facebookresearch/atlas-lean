/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SeparatedRCyclePermEGF

/-!
# Tests for marking points in permutations with uniform cycle length
-/

open MetaMathlibExt PowerSeries

variable {R : Type*} [CommRing R] [Algebra ℚ R] (x : R)

-- No marks impose no restriction, even on the empty permutation.
example (r : ℕ) (hr : 2 ≤ r) :
    permExcedanceCycleEGF
      (fun n σ => IsRCyclePerm r n σ ∧ FirstPointsInDistinctCycles 0 n σ) x 1 =
      permExcedanceCycleEGF (IsRCyclePerm r) x 1 := by
  simpa using rCyclePermEGF_firstPoints_iterate_derivative x r 0 hr

-- With two marked points in distinct transpositions, two additional labels are necessary.
private theorem two_pairs :
    (derivative (R := R))^[2] (permExcedanceCycleEGF
      (fun n σ => IsRCyclePerm 2 n σ ∧ FirstPointsInDistinctCycles 2 n σ) x 1) =
    C (x ^ 2) * (X ^ 2 * permExcedanceCycleEGF (IsRCyclePerm 2) x 1) := by
  rw [rCyclePermEGF_firstPoints_iterate_derivative x 2 2 (by decide)]
  have he : excedanceCount 1 (1 : Equiv.Perm (Fin 1)) = 0 := by decide
  simp [Finset.univ_unique, he, mul_assoc]

example : coeff 1 ((derivative (R := R))^[2] (permExcedanceCycleEGF
    (fun n σ => IsRCyclePerm 2 n σ ∧ FirstPointsInDistinctCycles 2 n σ) x 1)) = 0 := by
  rw [two_pairs, coeff_C_mul, coeff_X_pow_mul']
  simp

-- The two ways to pair the marks with two other points cancel the factorial denominator.
example : coeff 2 ((derivative (R := R))^[2] (permExcedanceCycleEGF
    (fun n σ => IsRCyclePerm 2 n σ ∧ FirstPointsInDistinctCycles 2 n σ) x 1)) = x ^ 2 := by
  rw [two_pairs, coeff_C_mul, coeff_X_pow_mul', ite_eq_left le_rfl,
    Nat.sub_self, coeff_permExcedanceCycleEGF]
  have he : excedanceCount 0 (1 : Equiv.Perm (Fin 0)) = 0 := by decide
  have hp : IsRCyclePerm 2 0 1 := by decide
  simp [Finset.univ_unique, Finset.filter_singleton, hp, he]
