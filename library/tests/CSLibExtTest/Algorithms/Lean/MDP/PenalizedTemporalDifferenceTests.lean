/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.PenalizedTemporalDifference
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Tests for penalized temporal differences

* One feature: `H = ℝ`, `Φ = id`, `T u = 2 + u / 2` (fixed point `4`) and the penalty `|θ|`. The
  solution is the soft threshold `θ = 3` of `T θ = 7/2` at level `1/2`.
* Without penalty the solution is the fixed point `4`.
* Attainment is needed: with `Φ = 0` and the penalty `exp`, no penalized regression has a minimizer
  and there is no solution.
-/

namespace Cslib.Algorithms.Lean.MarkovDecision.PenalizedTemporalDifference

/-! ### One feature -/

-- With the penalty `|θ|`, `θ = 3` is a solution: `(7/2 - θ')² + |θ'| ≥ 13/4 = (7/2 - 3)² + 3`.
example : IsPenalizedFixedPoint (fun u : ℝ ↦ 2 + u / 2) LinearMap.id (fun θ ↦ 1 * ‖θ‖) 3 := by
  intro θ'
  simp only [LinearMap.id_apply, one_mul, Real.norm_eq_abs]
  norm_num
  rcases le_or_gt 0 θ' with h | h
  · rw [abs_of_nonneg h]; nlinarith [sq_nonneg (θ' - 3)]
  · rw [abs_of_neg h]; nlinarith [sq_nonneg (7 / 2 - θ')]

-- Without penalty, the fixed point `4` is a solution.
example : IsPenalizedFixedPoint (fun u : ℝ ↦ 2 + u / 2) LinearMap.id (fun _ ↦ 0) 4 := by
  intro θ'
  norm_num
  positivity

/-! ### Attainment is needed -/

-- With `Φ = 0` and the penalty `exp`, the penalized regression has no minimizer.
example (y : ℝ) : ¬ ∃ θ : ℝ, ∀ θ', ‖y - (0 : ℝ →ₗ[ℝ] ℝ) θ‖ ^ 2 + Real.exp θ ≤
    ‖y - (0 : ℝ →ₗ[ℝ] ℝ) θ'‖ ^ 2 + Real.exp θ' := by
  rintro ⟨θ, hθ⟩
  have h := hθ (θ - 1)
  simp only [LinearMap.zero_apply, add_le_add_iff_left] at h
  exact absurd h (not_le.2 (Real.exp_lt_exp.2 (by linarith)))

-- With `Φ = 0` and the penalty `exp`, there is no solution, whatever the operator.
example (T : ℝ → ℝ) (θ : ℝ) :
    ¬ IsPenalizedFixedPoint T (0 : ℝ →ₗ[ℝ] ℝ) Real.exp θ := by
  intro hθ
  have h := hθ (θ - 1)
  simp only [LinearMap.zero_apply, add_le_add_iff_left] at h
  exact absurd h (not_le.2 (Real.exp_lt_exp.2 (by linarith)))

end Cslib.Algorithms.Lean.MarkovDecision.PenalizedTemporalDifference
