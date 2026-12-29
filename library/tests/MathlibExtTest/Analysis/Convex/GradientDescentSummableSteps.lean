/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.GradientDescentSummableSteps
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests for gradient descent with steps of finite sum

Every hypothesis of the theorems is proved in these tests. All runs are on the real line, with the
steps $\eta/(k+1)^2$.

* On $x^2/2$ from $1$: with $\eta = 1/4$, $(\pi/2) x_t \to 1$; with $\eta = 4$ the iterates reach
  $0$; with $\eta = 2$ they never reach it.
* On the cosine from $\pi/2$ with $\eta = 1/2$: its gradient $-\sin$ is $1$-Lipschitz and vanishes
  at $\pi$, and the distance of the iterates to $\pi$ stays above a positive multiple of $\pi/2$.
-/

open Filter Topology Real
open MathlibExt.Analysis.Convex.GradientDescentSummableSteps

/-! ### The square -/

example : Tendsto (fun t => π / 2 * gradientDescentTrajectory (fun x : ℝ => 1 / 2 * ‖x - 0‖ ^ 2)
    (fun k => 1 / 4 / (k + 1) ^ 2) 1 t) atTop (𝓝 1) := by
  have h := (summable_steps_quadratic (E := ℝ) 1 (1 / 4) 0 1).1 (by norm_num)
  have hsq : √((1 / 4 : ℝ) * 1) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) * 1 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsq, show π * (1 / 2) = π / 2 by ring, Real.sin_pi_div_two] at h
  simpa using h

example : ∃ t, gradientDescentTrajectory (fun x : ℝ => 1 / 2 * ‖x - 0‖ ^ 2)
    (fun k => 4 / (k + 1) ^ 2) 1 t = 0 :=
  (summable_steps_quadratic (E := ℝ) 1 4 0 1).2.2 (Or.inr ⟨2, by norm_num, by norm_num⟩)

example : ¬ ∃ t, gradientDescentTrajectory (fun x : ℝ => 1 / 2 * ‖x - 0‖ ^ 2)
    (fun k => 2 / (k + 1) ^ 2) 1 t = 0 := by
  rw [(summable_steps_quadratic (E := ℝ) 1 2 0 1).2]
  rintro (h | ⟨k, hk, h⟩)
  · norm_num at h
  · have h2 : k ^ 2 = 2 := by
      have h3 : ((k ^ 2 : ℕ) : ℝ) = 2 := by push_cast; linarith
      exact_mod_cast h3
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · interval_cases k
      simp at h2
    · nlinarith

/-! ### The cosine -/

-- The gradient of the cosine is minus the sine.
private lemma gradient_cos : gradient cos = fun x => -sin x := by
  funext x
  rw [gradient_eq_deriv', Real.deriv_cos]

example : ∃ c > 0, ∀ t, c * (π / 2) ≤
    |gradientDescentTrajectory cos (fun k => 1 / 2 / (k + 1) ^ 2) (π / 2) t - π| := by
  have hL : LipschitzWith 1 (gradient cos) := by
    rw [gradient_cos]
    exact Real.lipschitzWith_sin.neg
  have hxs : gradient cos π = 0 := by rw [gradient_cos]; simp
  obtain ⟨c, hc, h⟩ := (summable_steps_lower_bound hL hxs (1 / 2) (π / 2)).2.1
    (by norm_num) (by norm_num)
  refine ⟨c, hc, fun t => ?_⟩
  have h1 := h t
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    show π / 2 - π = -(π / 2) by ring, abs_neg, abs_of_pos (by positivity)] at h1
  exact h1
