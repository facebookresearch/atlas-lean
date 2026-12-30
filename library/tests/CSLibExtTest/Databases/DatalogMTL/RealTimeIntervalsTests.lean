/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.DatalogMTL.RealTimeIntervals
import Mathlib.Tactic.NormNum

/-!
# Tests for time intervals and metric ranges in real-time datalogMTL

* The dyadic interval `[1/2, 3)` contains `1/2` and `2` but not `3`.
* The dyadic interval `[1/4, 1/4]` has the single time point `1/4`.
* The dyadic interval `(-∞, 0)` contains `-1`.
* The metric ranges `[0, 1]` and `[0, +∞)` contain the delay `0`, and `(0, 1]` does not.
-/

namespace Cslib.Databases.DatalogMTL.Tests

open MathlibExt.Probability.KolmogorovContinuity (dyadicRationals)

/-- The finite bounds `k / 2 ^ n` used below are dyadic rationals. -/
private theorem dyadic_of_eq {q : ℚ} (k : ℤ) (n : ℕ) (h : (q : ℝ) = k / (2 : ℝ) ^ n) :
    (q : ℝ) ∈ dyadicRationals :=
  ⟨k, n, h⟩

/-- The dyadic interval `[1/2, 3)`. -/
private def halfToThree : DyadicInterval where
  lower := some (1 / 2, true)
  upper := some (3, false)
  nonempty := ⟨1, by norm_num [above, below]⟩
  lower_dyadic e he := by
    rw [Option.mem_def] at he
    cases he
    exact dyadic_of_eq 1 1 (by norm_num)
  upper_dyadic e he := by
    rw [Option.mem_def] at he
    cases he
    exact dyadic_of_eq 3 0 (by norm_num)

/-- The dyadic interval `[1/2, 3)` contains `1/2` and `2` but not `3`. -/
example : (1 / 2 : ℝ) ∈ halfToThree.toSet ∧ (2 : ℝ) ∈ halfToThree.toSet ∧
    (3 : ℝ) ∉ halfToThree.toSet := by
  simp only [DyadicInterval.mem_toSet_iff, halfToThree, Option.mem_def, Option.some.injEq,
    forall_eq']
  norm_num

/-- The dyadic interval `[1/4, 1/4]`. -/
private def quarter : DyadicInterval where
  lower := some (1 / 4, true)
  upper := some (1 / 4, true)
  nonempty := ⟨1 / 4, by norm_num [above, below]⟩
  lower_dyadic e he := by
    rw [Option.mem_def] at he
    cases he
    exact dyadic_of_eq 1 2 (by norm_num)
  upper_dyadic e he := by
    rw [Option.mem_def] at he
    cases he
    exact dyadic_of_eq 1 2 (by norm_num)

/-- The dyadic interval `[1/4, 1/4]` has the single time point `1/4`. -/
example : quarter.toSet = {((1 / 4 : ℚ) : ℝ)} :=
  (DyadicInterval.toSet_eq_singleton (I := quarter) rfl rfl).2.2

/-- The dyadic interval `(-∞, 0)`. -/
private def negatives : DyadicInterval where
  lower := none
  upper := some (0, false)
  nonempty := ⟨-1, by norm_num [above, below]⟩
  lower_dyadic e he := by
    rw [Option.mem_def] at he
    cases he
  upper_dyadic e he := by
    rw [Option.mem_def] at he
    cases he
    exact dyadic_of_eq 0 0 (by norm_num)

/-- The dyadic interval `(-∞, 0)` contains `-1`. -/
example : (-1 : ℝ) ∈ negatives.toSet := by
  simp only [DyadicInterval.mem_toSet_iff, negatives, Option.mem_def, Option.some.injEq,
    forall_eq', reduceCtorEq, IsEmpty.forall_iff, implies_true, true_and]
  norm_num

/-- A metric range from `0`, closed or open, to `1`, closed. -/
private def fromZeroToOne (closed : Bool) : MetricRange where
  lower := some (0, closed)
  upper := some (1, true)
  nonempty := ⟨1, by norm_num [above, below]⟩
  lower_dyadic e he := by
    rw [Option.mem_def] at he
    cases he
    exact dyadic_of_eq 0 0 (by norm_num)
  upper_dyadic e he := by
    rw [Option.mem_def] at he
    cases he
    exact dyadic_of_eq 1 0 (by norm_num)
  lower_nonneg := ⟨(0, closed), rfl, le_rfl⟩
  upper_nonneg e he := by
    rw [Option.mem_def] at he
    cases he
    norm_num

/-- The metric range `[0, 1]` contains the delay `0`, and `(0, 1]` does not. -/
example : (0 : ℝ) ∈ (fromZeroToOne true).toSet ∧ (0 : ℝ) ∉ (fromZeroToOne false).toSet :=
  ⟨(MetricRange.zero_mem_toSet_iff _).mpr rfl, fun h => by
    have := (MetricRange.zero_mem_toSet_iff _).mp h
    simp [fromZeroToOne] at this⟩

/-- The metric range `[0, +∞)`. -/
private def fromZero : MetricRange where
  lower := some (0, true)
  upper := none
  nonempty := ⟨0, by norm_num [above, below]⟩
  lower_dyadic e he := by
    rw [Option.mem_def] at he
    cases he
    exact dyadic_of_eq 0 0 (by norm_num)
  upper_dyadic e he := by
    rw [Option.mem_def] at he
    cases he
  lower_nonneg := ⟨(0, true), rfl, le_rfl⟩
  upper_nonneg e he := by
    rw [Option.mem_def] at he
    cases he

/-- The metric range `[0, +∞)` contains the delay `0`. -/
example : (0 : ℝ) ∈ fromZero.toSet :=
  (MetricRange.zero_mem_toSet_iff _).mpr rfl

end Cslib.Databases.DatalogMTL.Tests
