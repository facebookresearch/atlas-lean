/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.GradientDescentWithOldGradients
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for gradient descent with old gradients

On the real line with $f(y) = y^2 / 2$, so $L = 1$ and $f_* = 0$:

* with $\tau = 0$ and the step $1$ from the start $1$, the run is $1, 0, 0, \dots$ and the bound
  $1$ on the sum of the squared gradients is attained;
*  with the delay $1$, the step $1/2$ and the history $x_0 = 1$, $x_1 = 0$, the squared gradients
  from the step $1$ on add up to at most $1$;
*  with the step $1/2$ and the constant delay $1$ from $x_0 = 1$, the mean of the squared gradients
  at the first $n$ points is at most $2 / n$.

A constant function with its value as lower bound gives the bound $0$ for every delay. At
$\tau = 1$ the step $\eta L = 1/2$ satisfies the condition and the step $\eta L = 1$ does not. The
oscillation for $\tau = 1$ and $L = 1$ has the step $\eta L = 2 \sin(\pi / 6) = 1$, starts
$1, 1/2, -1/2, -1$, satisfies the delayed rule, has gradient norm $1$ at the step $3$, and its step
is at most $2 / (1 + 1)$.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Convex.GradientDescentWithOldGradients

open Finset MathlibExt.Analysis.Convex.GradientDescentWithOldGradients

/-- The gradient of `y ↦ y² / 2` on the real line is the identity. -/
theorem gradient_half_sq (y : ℝ) : gradient (fun y : ℝ => y ^ 2 / 2) y = y := by
  rw [gradient_eq_deriv']
  have : HasDerivAt (fun y : ℝ => y ^ 2 / 2) y y := by
    have := (hasDerivAt_pow 2 y).div_const 2
    convert this using 1
    push_cast
    ring
  exact this.deriv

/-- The gradient of `y ↦ y² / 2` is `1`-Lipschitz. -/
theorem lipschitz_gradient_half_sq :
    LipschitzWith ⟨1, zero_le_one⟩ (gradient fun y : ℝ => y ^ 2 / 2) := by
  have : (gradient fun y : ℝ => y ^ 2 / 2) = id := funext gradient_half_sq
  rw [this]
  exact LipschitzWith.id

/-- `y ↦ y² / 2` is differentiable. -/
theorem differentiable_half_sq : Differentiable ℝ fun y : ℝ => y ^ 2 / 2 := by fun_prop

/-- With `τ = 0` the condition is `ηL ≤ 1` and the theorem is the bound of gradient descent: for
`y² / 2` and the step `1` from the start `1`, the run is `1, 0, 0, …` and the bound
`2 · (1/2) / 1 = 1` is attained. -/
example (n : ℕ) :
    ∑ k ∈ range n, ‖gradient (fun y : ℝ => y ^ 2 / 2) (if k = 0 then (1 : ℝ) else 0)‖ ^ 2 ≤ 1 := by
  have h := sum_norm_gradient_sq_le (τ := 0) one_pos differentiable_half_sq
    lipschitz_gradient_half_sq (fun y => by positivity) one_pos (by norm_num)
    (fun k => if k = 0 then (1 : ℝ) else 0) id (fun k => ⟨le_rfl, by simp⟩)
    (fun k => by simp [gradient_half_sq]) n
  refine h.trans (le_of_eq ?_)
  norm_num

/-- A constant function with its value as lower bound: the bound on the mean of the squared
gradients is `0`, for every delay `τ`. -/
example (τ : ℕ) (x : ℕ → ℝ) (j : ℕ → ℕ) (hj : ∀ k, j k ≤ k ∧ k ≤ j k + τ)
    (hx : ∀ k, x (k + 1) =
      x k - (1 / (1 * (1 + τ : ℝ))) • gradient (fun _ : ℝ => (3 : ℝ)) (x (j k)))
    (n : ℕ) : (∑ k ∈ range n, ‖gradient (fun _ : ℝ => (3 : ℝ)) (x k)‖ ^ 2) / n ≤ 0 := by
  have hlip : LipschitzWith ⟨1, zero_le_one⟩ (gradient fun _ : ℝ => (3 : ℝ)) := by
    rw [show (gradient fun _ : ℝ => (3 : ℝ)) = fun _ => 0 from funext fun y => gradient_const y 3]
    exact (LipschitzWith.const 0).weaken zero_le
  have h := (average_norm_gradient_sq_le (L := 1) (fLow := 3) one_pos (differentiable_const 3)
    hlip (fun _ => le_rfl) x j hj hx n).2
  refine h.trans (le_of_eq ?_)
  simp

/-- At `τ = 1` the step `ηL = 1/2` satisfies the condition: `1/2 + (1/2)² = 3/4 ≤ 1`; the step
`ηL = 1` of the oscillation does not: `1 + 1² = 2`. -/
example : (1 / 2 : ℝ) + (1 / 2 * 1) ^ 2 ≤ 1 ∧ ¬ ((1 : ℝ) + (1 * 1) ^ 2 ≤ 1) := by norm_num

/-- A run with the delay `1` and the step `1/2` on `y² / 2`, from the history `x₀ = 1`, `x₁ = 0`. -/
noncomputable def run : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | (k + 2) => run (k + 1) - 1 / 2 * run k

/-- With the history `x₀ = 1`, `x₁ = 0`, the delay `1` and the step `1/2` on `y² / 2`, the squared
gradients from the step `1` on add up to at most `0 + 1 · 1 · (0 - 1)² = 1`. -/
example (n : ℕ) : ∑ k ∈ Ico 1 n, ‖gradient (fun y : ℝ => y ^ 2 / 2) (run k)‖ ^ 2 ≤ 1 := by
  have h := sum_norm_gradient_sq_le_of_history (τ := 1) (s := 1) one_pos differentiable_half_sq
    lipschitz_gradient_half_sq (fun y => by positivity) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num) run (fun k => k - 1) (fun k hk => ⟨Nat.sub_le k 1, by omega⟩) (fun k hk => ?_) n
  · refine h.trans (le_of_eq ?_)
    norm_num [run]
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    simp [run, gradient_half_sq]

/-- The run of the oscillation for `τ = 1` and `L = 1`: the step is `ηL = 2 sin(π/6) = 1` and the
run `cos(kπ/3)` starts `1, 1/2, -1/2, -1`. -/
example : 2 * Real.sin (Real.pi / (4 * ((1 : ℕ) : ℝ) + 2)) / 1 * 1 = 1 ∧
    Real.cos ((0 : ℕ) * (Real.pi / (2 * ((1 : ℕ) : ℝ) + 1))) = 1 ∧
    Real.cos ((1 : ℕ) * (Real.pi / (2 * ((1 : ℕ) : ℝ) + 1))) = 1 / 2 ∧
    Real.cos ((2 : ℕ) * (Real.pi / (2 * ((1 : ℕ) : ℝ) + 1))) = -1 / 2 ∧
    Real.cos ((3 : ℕ) * (Real.pi / (2 * ((1 : ℕ) : ℝ) + 1))) = -1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have : Real.pi / (4 * ((1 : ℕ) : ℝ) + 2) = Real.pi / 6 := by norm_num
    rw [this, Real.sin_pi_div_six]
    norm_num
  · simp
  · have : ((1 : ℕ) : ℝ) * (Real.pi / (2 * ((1 : ℕ) : ℝ) + 1)) = Real.pi / 3 := by norm_num
    rw [this, Real.cos_pi_div_three]
  · have : ((2 : ℕ) : ℝ) * (Real.pi / (2 * ((1 : ℕ) : ℝ) + 1)) = Real.pi - Real.pi / 3 := by
      push_cast
      ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  · have : ((3 : ℕ) : ℝ) * (Real.pi / (2 * ((1 : ℕ) : ℝ) + 1)) = Real.pi := by
      push_cast
      ring
    rw [this, Real.cos_pi]

/-- For `τ = 1` and `L = 1` the oscillating run satisfies the delayed rule from `k = 1` on, its
gradient has norm `1` at `k = 3`, and the step is at most `2 / (1 + 1) = 1`. -/
example : (Real.cos (((1 : ℕ) + 1 : ℕ) * (Real.pi / (2 * ((1 : ℕ) : ℝ) + 1))) =
      Real.cos ((1 : ℕ) * (Real.pi / (2 * ((1 : ℕ) : ℝ) + 1))) -
        (2 * Real.sin (Real.pi / (4 * ((1 : ℕ) : ℝ) + 2)) / 1) •
          gradient (fun y : ℝ => 1 * y ^ 2 / 2)
            (Real.cos (((1 - 1 : ℕ) : ℕ) * (Real.pi / (2 * ((1 : ℕ) : ℝ) + 1))))) ∧
    ‖gradient (fun y : ℝ => 1 * y ^ 2 / 2)
      (Real.cos (((1 * (2 * 1 + 1) : ℕ) : ℝ) * (Real.pi / (2 * ((1 : ℕ) : ℝ) + 1))))‖ = 1 ∧
    2 * Real.sin (Real.pi / (4 * ((1 : ℕ) : ℝ) + 2)) / 1 * 1 ≤ 2 / (1 + ((1 : ℕ) : ℝ)) := by
  obtain ⟨h1, h2, h3⟩ := quadratic_oscillation one_pos 1
  exact ⟨h1 1 le_rfl, h2 1, h3⟩

/-- With the step `1 / (L (1 + τ))`, here `L = 1`, `τ = 1`, on `y² / 2` with the constant delay `1`
from `x₀ = 1`, the mean of the squared gradients at the first `n` points is at most
`2 · 1 · 2 · (1/2) / n = 2 / n`. -/
example (x : ℕ → ℝ) (hx0 : x 0 = 1)
    (hx : ∀ k, x (k + 1) = x k - (1 / (1 * (1 + ((1 : ℕ) : ℝ)))) •
      gradient (fun y : ℝ => y ^ 2 / 2) (x (k - 1))) (n : ℕ) :
    (∑ k ∈ range n, ‖gradient (fun y : ℝ => y ^ 2 / 2) (x k)‖ ^ 2) / n ≤ 2 / n := by
  have h := (average_norm_gradient_sq_le (τ := 1) one_pos differentiable_half_sq
    lipschitz_gradient_half_sq (fun y => by positivity) x (fun k => k - 1)
    (fun k => ⟨Nat.sub_le k 1, by omega⟩) hx n).2
  refine h.trans (le_of_eq ?_)
  rw [hx0]
  norm_num

end MathlibExtTest.Analysis.Convex.GradientDescentWithOldGradients
