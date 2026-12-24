/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.RealNumbers.DenseJumpStaircase
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Jumps at interval endpoints and gaps of a dense staircase -/

open Real Set Filter Topology

namespace DenseJumpStaircaseTest

private noncomputable abbrev single := centeredJumpSum (fun _ : Unit ↦ (0 : ℝ)) (fun _ ↦ 3)

-- A centered step has three levels, with the midpoint attained only at its threshold.
example : single (-1) = 0 ∧ single 0 = 3 ∧ single 1 = 6 := by
  norm_num [single, centeredJumpSum]

private theorem full_acc (x : ℝ) : AccPt x (𝓟 (univ : Set ℝ)) := by
  apply accPt_iff_nhds.mpr
  intro U hU
  obtain ⟨δ, hδ, hs⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨x + δ / 2, ⟨hs ?_, mem_univ _⟩, ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq]
    have he : x + δ / 2 - x = δ / 2 := by ring
    rw [he, abs_of_pos (by positivity)]
    linarith
  · linarith

-- The threshold is a discontinuity on the line, but not relative to its singleton.
example : ¬ ContinuousAt single 0 ∧ ContinuousWithinAt single {0} 0 := by
  refine ⟨?_, continuousWithinAt_singleton⟩
  intro h
  exact (continuousWithinAt_centeredJumpSum_iff (t := fun _ : Unit ↦ (0 : ℝ))
    (w := fun _ ↦ 3) (by intro _; norm_num) Summable.of_finite (full_acc 0)).1
    h.continuousWithinAt ⟨(), rfl⟩

example : ContinuousAt single 1 := by
  apply (continuousWithinAt_univ single 1).mp
  apply (continuousWithinAt_centeredJumpSum_iff (t := fun _ : Unit ↦ (0 : ℝ))
    (w := fun _ ↦ 3) (by intro _; norm_num) Summable.of_finite (full_acc 1)).2
  simp

private noncomputable def rationalStair : ℝ → ℝ :=
  centeredJumpSum (Rat.cast : ℚ → ℝ) (fun q ↦ (1 / 2 : ℝ) ^ Encodable.encode q)

-- Strict growth does not give an interval in the range, even between two attained values.
example : ∃ z ∈ Ioo (rationalStair 0) (rationalStair 1), z ∉ range rationalStair := by
  have H := strictMono_centeredJumpSum_and_gaps (t := (Rat.cast : ℚ → ℝ)) Rat.denseRange_cast
    (w := fun q ↦ (1 / 2 : ℝ) ^ Encodable.encode q) (fun _ ↦ by positivity)
    summable_geometric_two_encode
  have h := H.2 _ _ (H.1 (show (0 : ℝ) < 1 by norm_num))
  change ¬ Ioo (rationalStair 0) (rationalStair 1) ⊆ range rationalStair at h
  exact Set.not_subset.mp h

-- The same witness has both one-sided boundary discontinuities and omits an interior range value.
example : ∃ F : ℝ → ℝ, ¬ ContinuousWithinAt F (Icc 0 1) 0 ∧ ¬ ContinuousWithinAt F (Icc 0 1) 1 ∧
    ¬ Ioo (0 : ℝ) 1 ⊆ F '' Icc 0 1 := by
  obtain ⟨F, _, hj, hg⟩ := exists_monotoneOn_rational_jumps_and_gaps
  exact ⟨F, by simpa using hj 0 (by norm_num), by simpa using hj 1 (by norm_num),
    hg 0 1 zero_lt_one⟩

end DenseJumpStaircaseTest
