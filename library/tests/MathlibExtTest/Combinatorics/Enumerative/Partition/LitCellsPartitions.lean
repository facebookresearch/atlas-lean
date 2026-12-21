/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.LitCellsPartitions
import Mathlib.Tactic.Ring

/-!
# Tests for bounded lit cells

These examples check the one-part decreasing bargraph, the triangle partition
series at zero, and, for the generating function, the one-part boundary, the
saturated staircase, and a strict bound with two allowed parts against explicit
generating polynomials.
-/

open PowerSeries MetaMathlibExt

example : litCellsDecreasing (Nat.Partition.indiscrete 5) = 5 :=
  litCellsDecreasing_indiscrete (by decide)

example : coeff 0 (trianglePartitionSeries 0) = 1 := by
  simp [trianglePartitionSeries_zero]

example : coeff 3 (trianglePartitionSeries 0) = 0 := by
  simp [trianglePartitionSeries_zero, coeff_one]

example :
    (mk fun n => ((Finset.univ.filter fun p : Nat.Partition n =>
      p.parts.card ≤ 1 ∧ litCellsDecreasing p ≤ 3).card : ℤ)) =
      1 + X + X ^ 2 + X ^ 3 := by
  rw [litCellsDecreasing_le_generatingFunction (s := 0) (by decide)]
  simp [triangularQBinomial_zero_right, MathlibExt.gaussBinom]

example :
    (mk fun n => ((Finset.univ.filter fun p : Nat.Partition n =>
      p.parts.card ≤ 3 ∧ litCellsDecreasing p ≤ 2).card : ℤ)) =
      1 + X + 2 * X ^ 2 + X ^ 3 := by
  rw [litCellsDecreasing_le_generatingFunction (s := 2) (by decide)]
  have h22 := triangularQBinomial_recursion.1 1 2 (by decide)
  simp only [Finset.sum_range_succ, triangularQBinomial_zero_right,
    triangularQBinomial_recursion.2.1, triangularQBinomial_recursion.2.2.2.2 1 2 (by decide)]
    at h22
  simp [Finset.sum_range_succ, triangularQBinomial_zero_right,
    triangularQBinomial_recursion.2.2.1, h22]
  ring

example :
    (mk fun n => ((Finset.univ.filter fun p : Nat.Partition n =>
      p.parts.card ≤ 2 ∧ litCellsDecreasing p ≤ 3).card : ℤ)) =
      1 + X + 2 * X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 5 := by
  rw [litCellsDecreasing_le_generatingFunction (s := 1) (by decide)]
  simp [Finset.sum_range_succ, triangularQBinomial_zero_right,
    triangularQBinomial_recursion.2.1, MathlibExt.gaussBinom]
  ring
