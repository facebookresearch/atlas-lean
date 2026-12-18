/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic.Linarith

/-!
# A symmetric first-order remainder forces a constant second derivative

Let `f : ℝ → ℝ` be twice differentiable. If the first-order Taylor remainder is symmetric,
`f x - f y - f' y (x - y) = f y - f x - f' x (y - x)` for all `x`, `y` (that is, the Bregman divergence of `f`
is symmetric), then `f''` is constant, so `f` is a polynomial of degree at most two.

## Main declarations

* `deriv_deriv_eq_const_of_bregman_symm`
-/

@[expose] public section

/-- If `f` and `f'` are differentiable and `f x - f y - f' y (x - y) = f y - f x - f' x (y - x)` for all
`x`, `y`, then `f''` is constant. -/
theorem deriv_deriv_eq_const_of_bregman_symm (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (hf' : Differentiable ℝ (deriv f))
    (hsym : ∀ x y : ℝ, f x - f y - deriv f y * (x - y) = f y - f x - deriv f x * (y - x)) :
    ∃ c : ℝ, ∀ x : ℝ, deriv (deriv f) x = c := by
  have heq : ∀ x y : ℝ, 2 * (f x - f y) = (deriv f x + deriv f y) * (x - y) := by
    intro x y; have h := hsym x y; nlinarith [h]
  have hA : ∀ x y : ℝ, deriv f x - deriv f y = deriv (deriv f) x * (x - y) := by
    intro x y
    have hfn_eq : (fun t => 2 * (f t - f y)) = (fun t => (deriv f t + deriv f y) * (t - y)) :=
      funext (fun t => heq t y)
    have hd1 : HasDerivAt (fun t => 2 * (f t - f y)) (2 * deriv f x) x := by
      have h1 : HasDerivAt f (deriv f x) x := (hf x).hasDerivAt
      have h2 : HasDerivAt (fun t => f t - f y) (deriv f x - 0) x :=
        h1.sub (hasDerivAt_const x (f y))
      have h3 : deriv f x - 0 = deriv f x := sub_zero _
      rw [h3] at h2
      exact h2.const_mul 2
    have hd2 : HasDerivAt (fun t => (deriv f t + deriv f y) * (t - y))
        ((deriv (deriv f) x + 0) * (x - y) + (deriv f x + deriv f y) * (1 - 0)) x := by
      have h1 : HasDerivAt (fun t => deriv f t + deriv f y) (deriv (deriv f) x + 0) x :=
        ((hf' x).hasDerivAt).add (hasDerivAt_const x (deriv f y))
      have h2 : HasDerivAt (fun t => t - y) ((1 : ℝ) - 0) x :=
        (hasDerivAt_id x).sub (hasDerivAt_const x y)
      exact h1.mul h2
    have hd1' : HasDerivAt (fun t => (deriv f t + deriv f y) * (t - y)) (2 * deriv f x) x := by
      rw [show (fun t => (deriv f t + deriv f y) * (t - y)) = (fun t => 2 * (f t - f y)) from hfn_eq.symm]
      exact hd1
    have key := hd2.unique hd1'
    linarith
  have hB : ∀ x y : ℝ, deriv f x - deriv f y = deriv (deriv f) y * (x - y) := by
    intro x y
    have hfn_eq : (fun t => 2 * (f x - f t)) = (fun t => (deriv f x + deriv f t) * (x - t)) :=
      funext (fun t => heq x t)
    have hd1 : HasDerivAt (fun t => 2 * (f x - f t)) (2 * (0 - deriv f y)) y := by
      have h1 : HasDerivAt f (deriv f y) y := (hf y).hasDerivAt
      have h2 : HasDerivAt (fun t => f x - f t) (0 - deriv f y) y :=
        (hasDerivAt_const y (f x)).sub h1
      exact h2.const_mul 2
    have hd2 : HasDerivAt (fun t => (deriv f x + deriv f t) * (x - t))
        ((0 + deriv (deriv f) y) * (x - y) + (deriv f x + deriv f y) * (0 - 1)) y := by
      have h1 : HasDerivAt (fun t => deriv f x + deriv f t) (0 + deriv (deriv f) y) y :=
        (hasDerivAt_const y (deriv f x)).add ((hf' y).hasDerivAt)
      have h2 : HasDerivAt (fun t => x - t) ((0 : ℝ) - 1) y :=
        (hasDerivAt_const y x).sub (hasDerivAt_id y)
      exact h1.mul h2
    have hd1' : HasDerivAt (fun t => (deriv f x + deriv f t) * (x - t)) (2 * (0 - deriv f y)) y := by
      rw [show (fun t => (deriv f x + deriv f t) * (x - t)) = (fun t => 2 * (f x - f t)) from hfn_eq.symm]
      exact hd1
    have key := hd2.unique hd1'
    linarith
  have hconst : ∀ x y : ℝ, deriv (deriv f) x = deriv (deriv f) y := by
    intro x y
    by_cases hxy : x = y
    · rw [hxy]
    · have h1 := hA x y
      have h2 := hB x y
      have h3 : deriv (deriv f) x * (x - y) = deriv (deriv f) y * (x - y) := by linarith
      exact mul_right_cancel₀ (sub_ne_zero.mpr hxy) h3
  exact ⟨deriv (deriv f) 0, fun x => hconst x 0⟩
