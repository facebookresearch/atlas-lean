/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.RandomMatrix.HermitianResolvent

open Matrix MeasureTheory Complex
open MathlibExt.Analysis.WignerSemicircleWanted.Analysis.WignerSemicircleProblem
open MathlibExt.Probability.RandomMatrix.HermitianResolvent

-- A nonreal off-diagonal pair: deletion leaves the scalar resolvent of zero at i.
example :
    let H : Matrix (Fin 2) (Fin 2) ℂ := !![0, I; -I, 0]
    let a : {j : Fin 2 // j ≠ 1} := ⟨0, by decide⟩
    minor H 1 I a a = I ∧ (∑ j, ‖resol H I 0 j‖ ^ 2) = 1 / 2 := by
  intro H a
  have h : H.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H]
  have hinv : resol H I = !![I / 2, I / 2; -I / 2, I / 2] := by
    apply inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, H, Matrix.one_apply] <;>
      ring_nf <;> simp
  have hr := schur_minor_ward (by decide) H h ⟨I, by simp⟩
  have hm : resol H I 0 0 - minor H 1 I a a =
      resol H I 0 1 * resol H I 1 0 / resol H I 1 1 :=
    hr.2.2.2.1 0 0 1 (by decide) (by decide)
  constructor
  · rw [hinv] at hm
    change I / 2 - minor H 1 I a a = I / 2 * (-I / 2) / (I / 2) at hm
    rw [mul_div_cancel_left₀ _ (by simp)] at hm
    linear_combination -hm
  · rw [(show (∑ j, ‖resol H I 0 j‖ ^ 2) = (resol H I 0 0).im / I.im from
      (hr.2.1 0).2.2.2), hinv]
    norm_num [Complex.div_im]

-- The zero matrix has a repeated eigenvalue. Its empirical transform at i is i, not 2i.
example :
    let H : Matrix (Fin 2) (Fin 2) ℂ := 0
    let h : H.IsHermitian := isHermitian_zero
    resolventTransform (empiricalSpectralMeasureHerm h) I = I := by
  intro H h
  have ht : (resol H I).trace / (2 : ℂ) = resolventTransform (empiricalSpectralMeasureHerm h) I :=
    (schur_minor_ward (by decide) H h ⟨I, by simp⟩).2.2.2.2.1
  have hi : resol H I = I • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    apply inv_eq_right_inv
    simp [H, smul_smul]
  rw [← ht, hi, trace_smul, trace_one]
  norm_num
