/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.PACLearning.ReplicableRounding

/-!
# Tests for randomized-threshold and random-grid rounding

Two estimates `3/10` and `1/2`:

* a threshold `θ = 2/5` separates them, and a threshold uniform on `[0, 1)` separates them with
  probability exactly `1/5`, so the bound `|x₁ - x₂| / (b - a)` is attained;
* on the grid of width `1`, offset `0` rounds `3/10` to `1/2` and offset `1/2` rounds it to
  `0`, both within `1/2` of `3/10`;
* of the ten thresholds `i / 10`, exactly two (`i = 4, 5`) separate them, within the bound `3`;
* of the four shifts `i / 4`, exactly two (`i = 1, 2`) put `0` and `1/2` in different cells of
  the grid of width `1`, within the bound `3`.
-/

open MeasureTheory ProbabilityTheory Set
open Cslib.MachineLearning.PACLearning.ReplicableRounding

namespace ReplicableRoundingTests

example : thresholdBit (2 / 5) (3 / 10) = false ∧ thresholdBit (2 / 5) (1 / 2) = true := by
  norm_num [thresholdBit]

-- The threshold bound is attained when both estimates lie in the interval.
example : (volume[|Ico (0 : ℝ) 1]).real {θ | thresholdBit θ (3 / 10) ≠ thresholdBit θ (1 / 2)} =
    1 / 5 := by
  have hset :
      {θ : ℝ | thresholdBit θ (3 / 10) ≠ thresholdBit θ (1 / 2)} = Ioc (3 / 10) (1 / 2) := by
    ext θ
    rw [mem_ofPred_eq, thresholdBit_ne_iff]
    norm_num
  have hsub : Ioc (3 / 10 : ℝ) (1 / 2) ⊆ Ico 0 1 := fun θ hθ => ⟨by linarith [hθ.1], by
    linarith [hθ.2]⟩
  rw [hset, measureReal_def, cond_apply measurableSet_Ico, inter_eq_right.2 hsub,
    Real.volume_Ico, Real.volume_Ioc]
  norm_num

example : (volume[|Ico (0 : ℝ) 1]).real {θ | thresholdBit θ (3 / 10) ≠ thresholdBit θ (1 / 2)} ≤
    1 / 5 := by
  have h := measureReal_thresholdBit_ne_le (zero_lt_one' ℝ) (3 / 10) (1 / 2)
  norm_num [abs_of_neg] at h ⊢
  linarith

-- Offset `0`: `3/10` lies in the cell `[0, 1)` and is rounded to its midpoint `1/2`.
example : gridRound 1 0 (3 / 10) = 1 / 2 := by
  have h : ⌊((3 : ℝ) / 10 - 0) / 1⌋ = 0 := by norm_num [Int.floor_eq_iff]
  rw [gridRound, h]
  norm_num

-- Offset `1/2`: `3/10` lies in the cell `[-1/2, 1/2)`, of index `-1`, and is rounded to `0`.
example : gridRound 1 (1 / 2) (3 / 10) = 0 := by
  have h : ⌊((3 : ℝ) / 10 - 1 / 2) / 1⌋ = -1 := by norm_num [Int.floor_eq_iff]
  rw [gridRound, h]
  norm_num

example (u : ℝ) : |gridRound 1 u (3 / 10) - 3 / 10| ≤ 1 / 2 :=
  abs_gridRound_sub_le one_pos u (3 / 10)

example : (volume[|Ico (0 : ℝ) 1]).real {u | ⌊(3 / 10 - u) / 1⌋ ≠ ⌊(1 / 2 - u) / 1⌋} ≤ 1 / 5 := by
  have h := measureReal_floor_sub_div_ne_le one_pos (3 / 10) (1 / 2)
  norm_num [abs_of_neg] at h ⊢
  linarith

-- Exactly the thresholds `4/10` and `5/10` separate `3/10` and `1/2`.
example : (Finset.univ.filter fun i : Fin 10 =>
    thresholdBit (0 + (1 - 0) * i / 10) (3 / 10) ≠ thresholdBit (0 + (1 - 0) * i / 10) (1 / 2)) =
      {4, 5} := by
  ext i
  fin_cases i <;> norm_num [thresholdBit]

example : ((Finset.univ.filter fun i : Fin 10 =>
    thresholdBit (0 + (1 - 0) * i / 10) (3 / 10) ≠
      thresholdBit (0 + (1 - 0) * i / 10) (1 / 2)).card : ℝ) ≤ 3 := by
  have h := card_thresholdBit_grid_ne_le (zero_lt_one' ℝ) 10 (3 / 10) (1 / 2)
  norm_num [abs_of_neg] at h ⊢
  linarith

example : (uniformOn (univ : Set (Fin 10))).real
    {i | thresholdBit (0 + (1 - 0) * i / 10) (3 / 10) ≠
      thresholdBit (0 + (1 - 0) * i / 10) (1 / 2)} ≤ 3 / 10 := by
  have h := measureReal_thresholdBit_grid_ne_le (zero_lt_one' ℝ) (by norm_num : 0 < 10)
    (3 / 10) (1 / 2)
  norm_num [abs_of_neg] at h ⊢
  linarith

-- Exactly the shifts `1/4` and `2/4` put `0` and `1/2` in different cells of the unit grid.
example : (Finset.univ.filter fun i : Fin 4 =>
    ⌊((0 : ℝ) - i * 1 / 4) / 1⌋ ≠ ⌊((1 : ℝ) / 2 - i * 1 / 4) / 1⌋) = {1, 2} := by
  ext i
  fin_cases i <;> norm_num [Int.floor_eq_iff]

example : (uniformOn (univ : Set (Fin 4))).real
    {i | ⌊((0 : ℝ) - i * 1 / 4) / 1⌋ ≠ ⌊((1 : ℝ) / 2 - i * 1 / 4) / 1⌋} ≤ 3 / 4 := by
  have h := measureReal_floor_sub_shift_ne_le one_pos (by norm_num : 0 < 4) 0 (1 / 2)
  norm_num at h ⊢
  linarith

end ReplicableRoundingTests
