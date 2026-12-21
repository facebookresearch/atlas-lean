/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.BrierDecomposition
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! # Tests for the decomposition of the Brier score

Four rounds with outcomes `true, false, true, true`, so the overall frequency of `true` is `3/4`.

* A constant forecast `c` has Brier score `c² - 3c/2 + 3/4`, computed round by round. Its
  calibration score is `(3/4 - c)²` and its refinement score `3/16 = (3/4)(1/4)`, and they add up
  to the Brier score, as the decomposition says.
* The constant forecast `3/4` is perfectly calibrated: its calibration score is `0`, and its
  Brier score is the uncertainty `3/16`.
* The forecasts `0, 0, 1, 1` have Brier score `1/4`. Their buckets have frequencies `1/2` and `1`,
  and the recalibrated forecasts `1/2, 1/2, 1, 1` have the smaller Brier score `1/8`, the
  refinement score.
-/

open Finset
open MathlibExt.GameTheory.DeterministicCalibration

namespace MathlibExtTest.GameTheory.BrierDecomposition

/-- The outcomes `true, false, true, true`. -/
def x4 : Fin 4 → Bool := ![true, false, true, true]

/-! ### A constant forecast -/

-- The Brier score of the constant forecast `c`, round by round.
private theorem brierScore_const (c : ℝ) :
    brierScore (fun _ : Fin 4 => c) x4 = c ^ 2 - 3 / 2 * c + 3 / 4 := by
  simp only [brierScore, Fin.sum_univ_four, x4]
  norm_num
  ring

private theorem image_const4 (c : ℝ) : univ.image (fun _ : Fin 4 => c) = {c} :=
  image_const univ_nonempty c

-- The calibration score of the constant forecast `c` is `(3/4 - c)²`.
private theorem realCalibrationScore_const (c : ℝ) :
    realCalibrationScore (fun _ : Fin 4 => c) x4 = (3 / 4 - c) ^ 2 := by
  classical
  rw [realCalibrationScore, image_const4, sum_singleton]
  simp only [true_and, filter_true, card_univ, Fintype.card_fin, card_filter, Fin.sum_univ_four,
    x4]
  norm_num

-- Its refinement score is `3/16`.
private theorem refinementScore_const (c : ℝ) :
    refinementScore (fun _ : Fin 4 => c) x4 = 3 / 16 := by
  classical
  rw [refinementScore, image_const4, sum_singleton, bucketFrequency]
  simp only [true_and, filter_true, card_univ, Fintype.card_fin, card_filter, Fin.sum_univ_four,
    x4]
  norm_num

-- The decomposition, checked on the constant forecast: `c² - 3c/2 + 3/4 = (3/4 - c)² + 3/16`.
example (c : ℝ) : c ^ 2 - 3 / 2 * c + 3 / 4 = (3 / 4 - c) ^ 2 + 3 / 16 := by
  rw [← brierScore_const, ← realCalibrationScore_const, ← refinementScore_const]
  exact (brierScore_decomposition _ _).1

-- The constant forecast `3/4` is perfectly calibrated, and its Brier score is `(3/4)(1 - 3/4)`.
example : realCalibrationScore (fun _ : Fin 4 => (3 / 4 : ℝ)) x4 = 0 ∧
    brierScore (fun _ : Fin 4 => (3 / 4 : ℝ)) x4 = 3 / 4 * (1 - 3 / 4) := by
  rw [realCalibrationScore_const, brierScore_const]
  norm_num

/-! ### Recalibration of two buckets -/

/-- The forecasts `0, 0, 1, 1`. -/
noncomputable def f4 : Fin 4 → ℝ := ![0, 0, 1, 1]

-- The frequencies of `true` in the two buckets are `1/2` and `1`.
private theorem bucketFrequency_f4 :
    bucketFrequency f4 x4 0 = 1 / 2 ∧ bucketFrequency f4 x4 1 = 1 := by
  classical
  simp only [bucketFrequency]
  rw [card_filter, card_filter, card_filter, card_filter]
  simp [Fin.sum_univ_four, f4, x4]

-- The forecasts `0, 0, 1, 1` have Brier score `1/4`.
example : brierScore f4 x4 = 1 / 4 := by
  simp only [brierScore, Fin.sum_univ_four, f4, x4]
  norm_num

-- The recalibrated forecasts `1/2, 1/2, 1, 1` have Brier score `1/8`, which the theorem
-- identifies with the refinement score of the forecasts `0, 0, 1, 1`.
example : brierScore (fun s => bucketFrequency f4 x4 (f4 s)) x4 = 1 / 8 ∧
    refinementScore f4 x4 = 1 / 8 := by
  have h : brierScore (fun s => bucketFrequency f4 x4 (f4 s)) x4 = 1 / 8 := by
    obtain ⟨h0, h1⟩ := bucketFrequency_f4
    simp only [brierScore, Fin.sum_univ_four]
    simp only [f4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h0 h1 ⊢
    rw [h0, h1]
    simp only [x4]
    norm_num
  exact ⟨h, (brierScore_recalibrate f4 x4).1 ▸ h⟩

end MathlibExtTest.GameTheory.BrierDecomposition
