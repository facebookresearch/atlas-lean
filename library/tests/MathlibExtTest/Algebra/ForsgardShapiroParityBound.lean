/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.ForsgardShapiroParityBound
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

open Polynomial MathlibExt.Algebra.ForsgardShapiroParityBoundAMR21Problem0015Wanted

example : ¬ forsgardShapiroParityBound := forsgardShapiroParityBound_refuted

example : coeffDifference ((X + C (1 : ℝ)) ^ 2) 1 = 3 := by
  norm_num [coeffDifference, coeff_X_add_one_pow, Nat.choose]

example : (((X + C (1 : ℝ)) ^ 13) * (C 38 * X ^ 2 - C 89 * X + C 83)).eval (-1) = 0 := by
  norm_num

example : (((X + C (1 : ℝ)) ^ 13) * (C 38 * X ^ 2 - C 89 * X + C 83)).eval 0 = 83 := by
  norm_num

example (f : ℝ[X]) : coeffDifference f 0 = f.coeff 0 ^ 2 := by
  simp [coeffDifference]

example (f : ℝ[X]) : coeffDifference f f.natDegree = f.coeff f.natDegree ^ 2 := by
  have h : f.coeff (f.natDegree + 1) = 0 := coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)
  simp [coeffDifference, h]

example : nonnegDifferenceIndices (0 : ℝ[X]) = [0] := by
  simp [nonnegDifferenceIndices, coeffDifference, Finset.range_one, Finset.sort_singleton]

private noncomputable def valley : ℝ[X] := X ^ 2 + (X + C 3)

private theorem valley_indices : nonnegDifferenceIndices valley = [0, 2] := by
  have hd : valley.natDegree = 2 := by
    unfold valley
    rw [natDegree_add_eq_left_of_natDegree_lt]
    · simp
    · simp
  rw [nonnegDifferenceIndices, hd]
  have hgood : ((Finset.range 3).filter fun k => 0 ≤ coeffDifference valley k) =
      ({0, 2} : Finset ℕ) := by
    ext k
    by_cases hk : k < 3
    · interval_cases k <;> norm_num [Finset.mem_filter, coeffDifference, valley, coeff_add,
        coeff_X_pow, coeff_X, coeff_C]
    · have hmiss : k ∉ ({0, 2} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      simp [Finset.mem_filter, hk, hmiss]
  have hset : ([0, 2] : List ℕ).toFinset = ({0, 2} : Finset ℕ) := by decide
  rw [hgood, ← hset]
  exact (List.toFinset_sort (· ≤ ·) (by decide)).mpr (by decide)

example : nonnegDifferenceIndices (X ^ 2 + X + C (3 : ℝ)) = [0, 2] := by
  simpa [valley, add_assoc] using valley_indices

example : parityChanges (X ^ 2 + X + C (3 : ℝ)) = 0 := by
  have h : X ^ 2 + X + C (3 : ℝ) = valley := by simp [valley, add_assoc]
  rw [h]
  simp [parityChanges, valley_indices]

example : parityChanges ((X + C (1 : ℝ)) ^ 2) = 2 := by
  have hd : ((X + C (1 : ℝ)) ^ 2).natDegree = 2 := by
    simp [natDegree_pow]
  have hgood : ((Finset.range 3).filter
      fun k => 0 ≤ coeffDifference ((X + C (1 : ℝ)) ^ 2) k) = Finset.range 3 := by
    ext k
    by_cases hk : k < 3
    · interval_cases k <;> norm_num [Finset.mem_filter, coeffDifference, coeff_X_add_one_pow,
        Nat.choose]
    · simp [Finset.mem_filter, hk]
  unfold parityChanges
  dsimp only
  rw [nonnegDifferenceIndices, hd, hgood, Finset.sort_range]
  decide
