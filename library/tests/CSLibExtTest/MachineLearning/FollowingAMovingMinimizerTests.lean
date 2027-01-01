/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.FollowingAMovingMinimizer
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Tests for following a moving minimizer

* Playing the previous target (`ρ = 0`) against targets `t / 10`: the error is at most `1/10`.
* Gradient steps of size `1/2` on `(x - t/10)² / 2` from `0`: the error is exactly
  `(1 - (1/2)^t) / 5`, it tends to `1/5`, and the regret after `T` rounds is at least
  `(T - 4) / 50`.
* The same losses in the general statement (`m = K = 1`): the factor is `1/2`, and the excess loss
  at round `t` is at most `((1/2)^t |x_0| + 1/5)² / 2`.
* Two rounds on `[-1, 1]` against a learner that plays the previous sign: the mean regret is `2`.
-/

namespace CSLibExtTest.MachineLearning.FollowingAMovingMinimizer

open Finset Filter Topology Cslib.MachineLearning.FollowingAMovingMinimizer

-- The targets `t / 10`.
private noncomputable def target (t : ℕ) : ℝ := t / 10

-- The learner that plays the previous target, and `0` at the start.
private noncomputable def previous : ℕ → ℝ
  | 0 => 0
  | t + 1 => target t

/-- Playing the previous target against targets `t / 10` (`ρ = 0`): the error is at most `1/10`. -/
example (t : ℕ) : ‖previous t - target t‖ ≤ 0 ^ t * ‖previous 0 - target 0‖ + (1 / 10) / (1 - 0) :=
  by
  have hd : ∀ s : ℕ, target (s + 1) - target s = 1 / 10 := fun s ↦ by
    simp only [target]; push_cast; ring
  obtain ⟨h1, h2⟩ := tracking_error_le previous target (v := 1 / 10) le_rfl (by norm_num)
    (fun s ↦ by simp [previous]) (fun s ↦ by rw [hd, Real.norm_eq_abs, abs_of_pos (by norm_num)])
    t
  exact h1.trans h2

-- The gradient steps of size `1/2` on `(x - t/10)² / 2`, from `0`.
private noncomputable def x : ℕ → ℝ
  | 0 => 0
  | t + 1 => x t - 1 / 2 * (1 * (x t - 1 / 10 * t))

/-- Gradient steps of size `1/2` on `(x - t/10)² / 2`: the error is exactly `(1 - (1/2)^t) / 5`, it
tends to `1/5`, and the regret after `T` rounds is at least `(T - 4) / 50`. -/
example : (∀ t : ℕ, 1 / 10 * t - x t = (1 - (1 / 2) ^ t) / 5) ∧
    Tendsto (fun t : ℕ ↦ 1 / 10 * t - x t) atTop (𝓝 (1 / 5)) ∧
    ∀ T : ℕ, ((T : ℝ) - 4) / 50 ≤ ∑ t ∈ range T, 1 / 2 * (x t - 1 / 10 * t) ^ 2 := by
  obtain ⟨-, -, h3, h4, h5⟩ := moving_quadratic_tracking (L := 1) (η := 1 / 2) (v := 1 / 10)
    (by norm_num) (by norm_num) (by norm_num) x rfl (fun t ↦ rfl)
  refine ⟨fun t ↦ (h3 t).trans (by norm_num; ring), ?_, fun T ↦ (le_of_eq ?_).trans (h5 T)⟩
  · convert h4 using 2; norm_num
  · norm_num; ring

-- The losses `f_t(x) = (x - t/10)² / 2`.
private noncomputable def f (t : ℕ) (y : ℝ) : ℝ := (y - t / 10) ^ 2 / 2

-- The gradient of `f_t` at `y` is `y - t/10`.
private theorem gradient_f (t : ℕ) (y : ℝ) : gradient (f t) y = y - t / 10 := by
  rw [gradient_eq_deriv']
  have : HasDerivAt (f t) (y - t / 10) y := by
    have h := (((hasDerivAt_id y).sub (hasDerivAt_const y ((t : ℝ) / 10))).pow 2).div_const
      (2 : ℝ)
    convert h using 1
    · funext z; simp [f]
    · simp only [Pi.sub_apply, id_eq]; ring
  exact this.deriv

/-- The losses `(x - t/10)² / 2` in the general statement (`m = K = 1`, step `1/2`): the factor is
`1/2`, and the excess loss at round `t` is at most `((1/2)^t |x_0| + 1/5)² / 2`. -/
example (y : ℕ → ℝ) (hy : ∀ t, y (t + 1) = y t - 1 / 2 * (y t - t / 10)) (t : ℕ) :
    f t (y t) - f t (t / 10) ≤ 1 / 2 * ((1 / 2) ^ t * |y 0 - 0 / 10| + 1 / 5) ^ 2 := by
  have hf : ∀ s, StrongConvexOn Set.univ 1 (f s) := fun s ↦ by
    rw [strongConvexOn_iff_convex]
    have e : (fun z : ℝ ↦ f s z - 1 / (2 : ℝ) * ‖z‖ ^ 2) =
        fun z ↦ (-(s : ℝ) / 10) * z + ((s : ℝ) / 10) ^ 2 / 2 := by
      funext z
      simp only [f, Real.norm_eq_abs, sq_abs]
      ring
    rw [e]
    exact ((LinearMap.mul ℝ ℝ (-(s : ℝ) / 10)).convexOn convex_univ).add
      (convexOn_const _ convex_univ)
  have hdiff : ∀ s, Differentiable ℝ (f s) := fun s ↦ by
    unfold f
    exact ((differentiable_id.sub_const _).pow 2).div_const 2
  have hlip : ∀ s, LipschitzWith 1 (gradient (f s)) := fun s ↦ by
    have e : gradient (f s) = fun z ↦ z - (s : ℝ) / 10 := funext (gradient_f s)
    rw [e]
    exact LipschitzWith.of_dist_le_mul fun a b ↦ by simp [Real.dist_eq]
  have h := (gradient_step_tracking_error_le (m := 1) (η := 1 / 2) (v := 1 / 10) (K := 1)
    (by norm_num) (by norm_num) f hf hdiff hlip (fun s ↦ (s : ℝ) / 10)
    (fun s ↦ by rw [gradient_f]; ring) (fun s ↦ by
      simp only [Real.norm_eq_abs]; push_cast
      rw [show ((s : ℝ) + 1) / 10 - s / 10 = 1 / 10 by ring]; norm_num [abs_of_pos])
    y (fun s ↦ by rw [gradient_f, hy, smul_eq_mul])).2.2.2.2 t
  have hρ : Real.sqrt (1 - 2 * (1 / 2) * 1 + (1 / 2) ^ 2 * ((1 : NNReal) : ℝ) ^ 2) = 1 / 2 := by
    rw [show (1 - 2 * (1 / 2) * 1 + (1 / 2) ^ 2 * ((1 : NNReal) : ℝ) ^ 2 : ℝ) = (1 / 2) ^ 2 by
      push_cast; norm_num]
    exact Real.sqrt_sq (by norm_num)
  simp only [Real.norm_eq_abs, hρ] at h
  refine h.trans (le_of_eq ?_)
  norm_num

open Cslib.MachineLearning.OnlineConvexLowerBound BooleanCube in
/-- Two rounds on `[-1, 1]` against a learner that plays the previous sign: the mean regret over the
`2 ^ 2` sign sequences is `2`. -/
example : (∑ σ : Fin 2 → Bool, ∑ t, (-cubeVal (σ t) * playAt 2 (fun t s ↦ if h : 0 < t then
    cubeVal (s ⟨t - 1, by omega⟩) else 0) σ t - -cubeVal (σ t) * cubeVal (σ t))) / 2 ^ 2 = 2 := by
  have h := (moving_comparators_mean_regret 1
    (fun t s ↦ if h : 0 < t then cubeVal (s ⟨t - 1, by omega⟩) else 0)).1
  simpa [one_add_one_eq_two, Fin.sum_univ_two] using h

end CSLibExtTest.MachineLearning.FollowingAMovingMinimizer
