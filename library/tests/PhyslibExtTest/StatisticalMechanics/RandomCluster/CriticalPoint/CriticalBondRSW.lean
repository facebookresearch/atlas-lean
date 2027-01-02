/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.StatisticalMechanics.RandomCluster.CriticalPoint.CriticalBondRSW

/-!
# Critical box crossings

## i. Boundary cases and uniform estimates

The two-sided estimate includes width one. A zero-width box has a certain crossing.
-/

open MeasureTheory StatMech StatMech.RSW.Box
open MathlibExt.Probability.Percolation.RSWCriticalBondWanted
open scoped NNReal

example : criticalBondMeasure = bernoulliProductMeasure (1 / 2 : ℝ≥0) (by norm_num) := rfl

example : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
    c ≤ criticalBondMeasure.real (horizontalCrossingEvent 0 (2 * n) 0 n) := by
  obtain ⟨c, hc, h⟩ := rsw_box_crossing_lower 2 (by norm_num)
  refine ⟨c, hc, fun n => ?_⟩
  have he : ⌊(2 : ℝ) * n⌋ = 2 * (n : ℤ) := by
    simpa using Int.floor_intCast (R := ℝ) (2 * (n : ℤ))
  simpa [boxCrossingEvent, he, Int.toNat_of_nonneg (show 0 ≤ 2 * (n : ℤ) by omega)] using h n

example : criticalBondMeasure.real (horizontalCrossingEvent 0 1 0 1) < 1 := by
  obtain ⟨c, hc, h⟩ := rsw_box_crossing_two_sided 1 (by norm_num)
  have h1 := (h 1 (by norm_num)).2
  norm_num [boxCrossingEvent] at h1
  exact lt_of_le_of_lt h1 (by linarith)

example (n : ℕ) : criticalBondMeasure.real (horizontalCrossingEvent 0 0 0 n) = 1 := by
  have he : horizontalCrossingEvent 0 0 0 n = Set.univ := by
    apply Set.eq_univ_of_forall
    intro ω
    have hz : (fun _ => 0) ∈ rect 0 0 0 n := ⟨le_rfl, le_rfl, le_rfl, by simp⟩
    exact ⟨⟨_, hz, rfl⟩, ⟨_, hz, rfl⟩, .refl _⟩
  rw [he, probReal_univ]
