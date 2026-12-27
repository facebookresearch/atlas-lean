/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.Particles.StandardModel.OneLoopReferenceStep
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open PhyslibExt.Particles.StandardModel Real WantedExt.Physics

-- Every allowed reference measurement is recovered at its own scale.
example (nf : Fin 17) (Q₀ a₀ : {x : ℝ // 0 < x}) :
    oneLoopReferenceStep nf Q₀ a₀ Q₀ = some a₀.val := by
  have hQ : Q₀.val ^ 2 ≠ 0 := pow_ne_zero _ Q₀.property.ne'
  simp [oneLoopReferenceStep, div_self hQ]

-- At the upper flavor bound, b a₀ = 1. The three denominators are 2, 0 and −1.
example :
    let step := fun t : ℝ => oneLoopReferenceStep 16
      ⟨1, one_pos⟩ ⟨12 * π, mul_pos (by norm_num) pi_pos⟩ ⟨exp t, exp_pos t⟩
    step (1 / 2) = some (6 * π) ∧ step (-1 / 2) = none ∧ step (-1) = none := by
  have hb : (one_loop_beta_coefficient_three_colors (16 : Fin 17).val).val * (12 * π) = 1 := by
    change (one_loop_beta_coefficient_three_colors 16).val * (12 * π) = 1
    have hπ : 12 * π ≠ 0 := mul_ne_zero (by norm_num) pi_ne_zero
    rw [(one_loop_beta_coefficient_three_colors 16).property, div_mul_cancel₀ _ hπ]
    norm_num
  simp only [oneLoopReferenceStep, hb, one_pow, div_one, log_pow, log_exp, one_mul]
  norm_num <;> ring
