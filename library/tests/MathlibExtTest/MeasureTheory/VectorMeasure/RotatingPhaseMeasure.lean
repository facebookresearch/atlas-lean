/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.VectorMeasure.RotatingPhaseMeasure

open Set MeasureTheory Function

attribute [local instance] Measure.Subtype.measureSpace

-- The interval of length zero carries no rotating mass.
example : rotatingPhaseMeasure 0 = 0 := by
  have hv : (volume : Measure (Icc (0 : ℝ) 0)) = 0 := by
    rw [← Measure.measure_univ_eq_zero, Measure.Subtype.volume_univ nullMeasurableSet_Icc]
    simp
  rw [rotatingPhaseMeasure, hv]
  ext S hS
  rw [withDensityᵥ_apply (by simp) hS]
  simp

-- The norm of the entire measure on the interval of length two really is two.
example : (rotatingPhaseMeasure 2).variation.real univ = 2 :=
  (rotatingPhaseMeasure_variation (t := 2) (by norm_num)).2

-- On the whole unit interval, the mass has smaller magnitude than the variation norm.
example : ‖rotatingPhaseMeasure 1 univ‖ < 1 := by
  have hv : volume (univ : Set (Icc (0 : ℝ) 1)) = 1 := by
    rw [Measure.Subtype.volume_univ nullMeasurableSet_Icc, Real.volume_Icc]
    norm_num
  simpa only [Measure.real, hv, ENNReal.toReal_one] using
    norm_rotatingPhaseMeasure_lt_length (t := 1) MeasurableSet.univ (hv ▸ one_ne_zero)

-- Even when the disjoint sets cover the entire interval, the sum cannot attain its variation.
example (E : ℕ → Set (Icc (0 : ℝ) 3)) (hm : ∀ n, MeasurableSet (E n))
    (hd : Pairwise (Disjoint on E)) : (∑' n, ‖rotatingPhaseMeasure 3 (E n)‖) ≠
      (rotatingPhaseMeasure 3).variation.real univ := by
  rw [(rotatingPhaseMeasure_variation (t := 3) (by norm_num)).2]
  exact (rotatingPhaseMeasure_tsum_lt (by norm_num) E hm hd).2.ne

-- A sequence consisting entirely of empty sets is allowed; summability does not require a cover.
example : Summable (fun _ : ℕ ↦ ‖rotatingPhaseMeasure 1 ∅‖) :=
  (rotatingPhaseMeasure_tsum_lt zero_lt_one (fun _ ↦ ∅) (fun _ ↦ MeasurableSet.empty)
    (fun _ _ _ ↦ disjoint_bot_left)).1
