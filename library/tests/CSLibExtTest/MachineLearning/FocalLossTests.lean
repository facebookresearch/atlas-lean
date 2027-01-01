/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.FocalLoss
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum

/-!
# Tests for the focal loss

* For $\gamma = 2$ and $p = 9/10$, the focal loss has a minimizer on $(0, 1)$ and every minimizer
  lies in $(1/2, 9/10)$.
* For $\gamma = 2$ and $p = 9/10$, the report $9/10$ has a focal loss more than twice that of the
  report $7/10$.
* For $\gamma = 2$ the focal margin loss is classification-calibrated.
* For $\gamma = 0$, the cross-entropy, the recovery map is the identity on $(0, 1)$, and every
  minimizer of the cross-entropy on $(0, 1)$ is $p$.

The last two examples assume $q \in (0, 1)$, and the last one also that $q$ minimizes the
cross-entropy on $(0, 1)$; the others have no hypothesis.
-/

namespace CSLibExtTest.MachineLearning.FocalLoss

open Set Cslib.MachineLearning.FocalLoss Cslib.MachineLearning.ClassificationCalibration

/-- For $\gamma = 2$ and $p = 9/10$, the focal loss has a minimizer on $(0, 1)$ and every minimizer
lies in $(1/2, 9/10)$. -/
example : (∃ q ∈ Ioo (0 : ℝ) 1, IsMinOn (focalLoss 2 (9 / 10)) (Ioo 0 1) q) ∧
    ∀ q ∈ Ioo (0 : ℝ) 1, IsMinOn (focalLoss 2 (9 / 10)) (Ioo 0 1) q →
      1 / 2 < q ∧ q < 9 / 10 :=
  focalLoss_minimizers (by norm_num) (by norm_num) (by norm_num)

-- The 4 logarithms in terms of `log 2`, `log 3`, `log 7` and `log 10`.
private theorem logs :
    Real.log (9 / 10) = 2 * Real.log 3 - Real.log 10 ∧
    Real.log (1 - 9 / 10) = -Real.log 10 ∧
    Real.log (7 / 10) = Real.log 7 - Real.log 10 ∧
    Real.log (1 - 7 / 10) = Real.log 3 - Real.log 10 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Real.log_div (by norm_num) (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
      Real.log_pow]
    push_cast
    ring
  · rw [show (1 : ℝ) - 9 / 10 = 10⁻¹ by norm_num, Real.log_inv]
  · rw [Real.log_div (by norm_num) (by norm_num)]
  · rw [show (1 : ℝ) - 7 / 10 = 3 / 10 by norm_num, Real.log_div (by norm_num) (by norm_num)]

-- `3 log 10 ≤ 10 log 2 + 1000/1024 - 1`.
private theorem log_ten_le : 3 * Real.log 10 ≤ 10 * Real.log 2 + (1000 / 1024 - 1) := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1000 / 1024 by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num), show (1000 : ℝ) = 10 ^ 3 by norm_num,
    show (1024 : ℝ) = 2 ^ 10 by norm_num, Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith

-- `5 log 3 ≥ 8 log 2 + 1 - 256/243`.
private theorem log_three_ge : 8 * Real.log 2 + (1 - 256 / 243) ≤ 5 * Real.log 3 := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 256 / 243 by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num), show (256 : ℝ) = 2 ^ 8 by norm_num,
    show (243 : ℝ) = 3 ^ 5 by norm_num, Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith

-- `log 7 ≥ 3 log 2 + 1 - 8/7`.
private theorem log_seven_ge : 3 * Real.log 2 + (1 - 8 / 7) ≤ Real.log 7 := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 / 7 by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num,
    Real.log_pow] at h
  push_cast at h
  linarith

/-- For $\gamma = 2$ and $p = 9/10$, the report $9/10$ has a focal loss more than twice that of the
report $7/10$. -/
example : 2 * focalLoss 2 (9 / 10) (7 / 10) < focalLoss 2 (9 / 10) (9 / 10) := by
  obtain ⟨h9, h1, h7, h3⟩ := logs
  have h2 := Real.log_two_gt_d9
  have h2' := Real.log_two_lt_d9
  have := log_ten_le
  have := log_three_ge
  have := log_seven_ge
  simp only [focalLoss, Real.rpow_two, h9, h1, h7, h3]
  norm_num
  linarith

/-- For $\gamma = 2$ the focal margin loss is classification-calibrated. -/
example : IsClassificationCalibrated (focalMargin 2) :=
  isClassificationCalibrated_focalMargin (by norm_num)

/-- For $\gamma = 0$ the recovery map is the identity on $(0, 1)$. -/
example (q : ℝ) (hq : q ∈ Ioo (0 : ℝ) 1) : focalRecovery 0 q = q := by
  have h0 : q ≠ 0 := hq.1.ne'
  have h1 : 1 - q ≠ 0 := by linarith [hq.2]
  simp only [focalRecovery, Real.rpow_zero, zero_mul, sub_zero]
  field_simp
  ring

/-- For $\gamma = 0$, every minimizer of the cross-entropy on $(0, 1)$ is $p$. -/
example (p q : ℝ) (hq : q ∈ Ioo (0 : ℝ) 1) (hmin : IsMinOn (focalLoss 0 p) (Ioo 0 1) q) :
    p = q := by
  have h0 : q ≠ 0 := hq.1.ne'
  have h1 : 1 - q ≠ 0 := by linarith [hq.2]
  rw [eq_focalRecovery_of_isMinOn le_rfl hq hmin]
  simp only [focalRecovery, Real.rpow_zero, zero_mul, sub_zero]
  field_simp
  ring

end CSLibExtTest.MachineLearning.FocalLoss
