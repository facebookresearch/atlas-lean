/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.SkewSymmetricScores
import Mathlib.Tactic

/-!
# Tests for scores of skew-symmetric matrices

* `one_cycle`: three items with `Y₀₁ = 1`, `Y₁₂ = 1`, `Y₂₀ = 0`: the row means are
  `(1/3, 0, -1/3)`, the misfit over ordered pairs is `8/3`, the sum of the squared triangle sums is
  `24`, and no scores explain the matrix.
* `exact_scores`: four items with `Y i j = r i - r j` for `r = (0, 1, 2, 5)`: the row means are
  `r - 2` and the misfit of the row means is `0`.
* `one_item`, `no_item`: one item and no item, where the misfit of the row means is `0`.
* `rock_paper_scissors_two`: with `c = 2`, every choice of scores has misfit at least `24`.
-/

open Finset MathlibExt.LinearAlgebra.Matrix.SkewSymmetricScores MathlibExt.GameTheory.ZeroSumLP

namespace MathlibExtTest.LinearAlgebra.Matrix.SkewSymmetricScores

-- Three items with one cycle of sum `2`.
noncomputable def cycle3 : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; -1, 0, 1; 0, -1, 0]

theorem cycle3_skew : ∀ i j, cycle3 j i = -cycle3 i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [cycle3]

theorem one_cycle :
    rowMean cycle3 = ![1 / 3, 0, -1 / 3] ∧ misfit cycle3 (rowMean cycle3) = 8 / 3 ∧
      ∑ i, ∑ j, ∑ k, (cycle3 i j + cycle3 j k + cycle3 k i) ^ 2 = 24 ∧
      ¬ ∃ r : Fin 3 → ℝ, ∀ i j, cycle3 i j = r i - r j := by
  have hmean : rowMean cycle3 = ![1 / 3, 0, -1 / 3] := by
    funext i
    fin_cases i <;> norm_num [rowMean, cycle3, Fin.sum_univ_three]
  have htri : ∑ i, ∑ j, ∑ k, (cycle3 i j + cycle3 j k + cycle3 k i) ^ 2 = 24 := by
    simp [cycle3, Fin.sum_univ_three]
    norm_num
  refine ⟨hmean, ?_, htri, fun h => ?_⟩
  · rw [misfit_rowMean cycle3_skew, htri]
    norm_num
  · have := ((exists_scores_iff cycle3).1.mp h) 0 1 2
    norm_num [cycle3] at this

-- Four items whose matrix comes from the scores `(0, 1, 2, 5)`.
noncomputable def scores4 : Fin 4 → ℝ := ![0, 1, 2, 5]

noncomputable def exact4 : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => scores4 i - scores4 j

theorem exact_scores :
    (∀ i, rowMean exact4 i = scores4 i - 2) ∧ misfit exact4 (rowMean exact4) = 0 := by
  have hex : ∀ i j, exact4 i j = scores4 i - scores4 j := fun i j => rfl
  have hskew : ∀ i j, exact4 j i = -exact4 i j := fun i j => by rw [hex, hex]; ring
  have hmean : ∀ i, rowMean exact4 i = scores4 i - 2 := by
    intro i
    fin_cases i <;> norm_num [rowMean, exact4, scores4, Fin.sum_univ_four]
  refine ⟨hmean, ?_⟩
  have hfit : misfit exact4 scores4 = 0 := by
    simp only [misfit, hex, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sum_const_zero]
  have hiff := (misfit_eq_misfit_rowMean_add hskew scores4).2
  rw [← hiff.mpr ⟨2, fun i => by rw [hmean]; ring⟩, hfit]

theorem one_item (Y : Matrix (Fin 1) (Fin 1) ℝ) (hY : ∀ i j, Y j i = -Y i j) :
    misfit Y (rowMean Y) = 0 := by
  have h0 : Y 0 0 = 0 := by have := hY 0 0; linarith
  rw [misfit_rowMean hY]
  simp [h0]

theorem no_item (Y : Matrix (Fin 0) (Fin 0) ℝ) (hY : ∀ i j, Y j i = -Y i j) :
    misfit Y (rowMean Y) =
      (∑ i, ∑ j, ∑ k, (Y i j + Y j k + Y k i) ^ 2) / (3 * Fintype.card (Fin 0)) ∧
    misfit Y (rowMean Y) = 0 :=
  ⟨misfit_rowMean hY, by simp [misfit]⟩

theorem rock_paper_scissors_two :
    ∀ r, 24 ≤ misfit ((2 : ℝ) • rockPaperScissors) r := by
  intro r
  have h := (rockPaperScissors_scores 2).2.2.2 r
  norm_num at h
  linarith

end MathlibExtTest.LinearAlgebra.Matrix.SkewSymmetricScores
