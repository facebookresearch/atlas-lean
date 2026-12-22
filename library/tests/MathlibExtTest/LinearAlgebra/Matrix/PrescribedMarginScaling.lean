/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.Matrix.PrescribedMarginScaling
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Prescribed-margin scaling checks -/

open SinkhornMargins

-- On a rectangular table the two steps use different denominators, preserving structural zeros.
example : marginScalingTable (!![1, 0, 1; 0, 1, 1] : Matrix (Fin 2) (Fin 3) ℝ)
    ![4, 2] ![3, 2, 1] 1 = !![3, 0, 2 / 3; 0, 2, 1 / 3] := by
  rw [marginScalingTable_succ _ _ _ 0, marginScalingTable_zero]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [scaleRows, scaleColumns, rowTotals, colTotals, Fin.sum_univ_two,
      Fin.sum_univ_three]

-- The first full cycle is column-normalized, not necessarily row-normalized.
example : marginScalingTable (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ)
    (fun _ => 1) (fun _ => 1) 1 = !![1, 1 / 3; 0, 2 / 3] := by
  rw [marginScalingTable_succ _ _ _ 0, marginScalingTable_zero]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [scaleRows, scaleColumns, rowTotals, colTotals, Fin.sum_univ_two]

-- With unit margins, the zero at (1,0) forces a zero at (0,1), so exact support is impossible.
example : ¬ HasSameSupportMargins (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ)
    (fun _ => 1) (fun _ => 1) := by
  rintro ⟨B, hn, hs, hr, hc⟩
  have hz : ¬ 0 < B 1 0 := by
    intro hb
    have h := (hs 1 0).mp hb
    norm_num at h
  have hzero : B 1 0 = 0 := le_antisymm (le_of_not_gt hz) (hn 1 0)
  have hrow : B 0 0 + B 0 1 = 1 := by
    simpa [rowTotals, Fin.sum_univ_two] using congrFun hr (0 : Fin 2)
  have hcol : B 0 0 + B 1 0 = 1 := by
    simpa [colTotals, Fin.sum_univ_two] using congrFun hc (0 : Fin 2)
  have hpos : 0 < B 0 1 := (hs 0 1).mpr (by norm_num)
  linarith
