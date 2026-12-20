/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.DyadicHedge
import Mathlib.Tactic

open Cslib.MachineLearning.DyadicHedge Cslib.MachineLearning.Hedge Finset Real

-- At six rounds the third epoch is partial, and the next epoch is still empty.
example : epoch 0 [1, 2, 3, 4, 5, 6] = [1] ∧ epoch 1 [1, 2, 3, 4, 5, 6] = [2, 3] ∧
    epoch 2 [1, 2, 3, 4, 5, 6] = [4, 5, 6] ∧ epoch 3 [1, 2, 3, 4, 5, 6] = [] := by decide

private def v : Fin 2 → ℝ := ![0, 1]
private def rev : Fin 2 → ℝ := ![1, 0]

private theorem halfLoss : roundLoss (fun _ : Fin 2 => 1) v = 1 / 2 ∧
    roundLoss (fun _ : Fin 2 => 1) rev = 1 / 2 := by
  norm_num [roundLoss, total, Fin.sum_univ_two, v, rev]

-- At round three the low-loss action from round two is given strictly more mass: the
-- expected loss is below a half although each of the first two rounds costs a half.
example : loss [v, v, v] < 3 / 2 := by
  let η := √(8 * Real.log 2 / 2)
  have pos : 0 < η := sqrt_pos.mpr (by positivity)
  have learn : roundLoss (update η (fun _ : Fin 2 => 1) v) v < 1 / 2 := by
    have ex := Real.exp_lt_one_iff.mpr (neg_neg_of_pos pos)
    simp only [roundLoss, total, update, Fin.sum_univ_two]
    change _ < _; norm_num [v]
    apply (div_lt_iff₀ (by positivity)).mpr; linarith
  change (∑ j ∈ range 2, algLoss (√(8 * log 2 / (2 : ℝ)^j)) (epoch j [v, v, v]) (fun _ => 1)) < _
  rw [sum_range_succ, sum_range_succ, sum_range_zero, zero_add]
  change roundLoss (fun _ => 1) v + 0 +
      (roundLoss (fun _ => 1) v + (roundLoss (update _ (fun _ => 1) v) v + 0)) < _
  norm_num only [pow_one, halfLoss.1, add_zero]; linarith

-- In round four a new epoch begins. Its first prediction is uniform and therefore
-- pays one half even though the losses in the preceding epoch favored the other action.
example : loss [v, v, v, rev] = loss [v, v, v] + 1 / 2 := by
  change (∑ j ∈ range 3, algLoss (√(8 * log 2 / (2:ℝ)^j)) (epoch j [v,v,v,rev]) _) =
    (∑ j ∈ range 2, algLoss (√(8 * log 2 / (2:ℝ)^j)) (epoch j [v,v,v]) _) + 1/2
  rw [sum_range_succ, sum_range_succ (n := 1), sum_range_succ (n := 1)]
  change _ + (roundLoss (fun _ => 1) rev + 0) = _ + 1/2
  rw [halfLoss.2, add_zero]; rfl
