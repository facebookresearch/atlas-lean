/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.MatthewsCorrelation
import Mathlib.Tactic

/-! # Tests for the Matthews correlation

* For $TP = 40$, $FP = 10$, $FN = 20$, $TN = 30$: the informedness is $5/12$, the markedness
  $2/5$, and the square of the Matthews correlation is their product $1/6$; the three are positive.
* A perfect classifier, $TP = 3$, $FP = FN = 0$, $TN = 2$, has the Matthews correlation $1$.
* The table $TP = 2$, $FP = 4$, $FN = 1$, $TN = 2$ has $TP \cdot TN = FP \cdot FN$, so its Matthews
  correlation is $0$ and the prediction is independent of the label.

Every hypothesis of the theorems is proved for these examples. -/

namespace CSLibExtTest.MachineLearning.MatthewsCorrelation

open Cslib.MachineLearning.MatthewsCorrelation

/-- For $TP = 40$, $FP = 10$, $FN = 20$, $TN = 30$, the informedness is $5/12$, the markedness
$2/5$, and the square of the Matthews correlation is $1/6$. -/
example : informedness 40 10 20 30 = 5 / 12 ∧ markedness 40 10 20 30 = 2 / 5 ∧
    mcc 40 10 20 30 ^ 2 = 1 / 6 := by
  refine ⟨by norm_num [informedness], by norm_num [markedness], ?_⟩
  rw [mcc_sq_eq_mul (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num [informedness, markedness]

/-- The three numbers are positive for this table, as `40 · 30 − 10 · 20 > 0`. -/
example : 0 < mcc 40 10 20 30 := by
  have h := (sign_eq (tp := 40) (fp := 10) (fn := 20) (tn := 30) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).1
  rw [sign_pos (by norm_num : (0 : ℝ) < 40 * 30 - 10 * 20)] at h
  exact sign_eq_one_iff.1 h

/-- A perfect classifier has the Matthews correlation $1$. -/
example : mcc 3 0 0 2 = 1 :=
  ((mcc_mem_Icc (by norm_num) le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2.1).2 ⟨rfl, rfl⟩

/-- With `TP · TN = FP · FN` the Matthews correlation is `0`, and the prediction is independent of
the label. -/
example : mcc 2 4 1 2 = 0 ∧ ∀ a b : Bool, law 2 4 1 2 (a, b) =
      (∑ b', law 2 4 1 2 (a, b')) * (∑ a', law 2 4 1 2 (a', b)) := by
  have h0 : mcc 2 4 1 2 = 0 := by norm_num [mcc]
  exact ⟨h0, (mcc_eq_zero_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1 h0⟩

end CSLibExtTest.MachineLearning.MatthewsCorrelation
