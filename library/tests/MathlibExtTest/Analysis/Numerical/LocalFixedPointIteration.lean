/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import MathlibExt.Analysis.Numerical.LocalFixedPointIteration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Regression examples for sign changes, the limiting absolute ratio, and finite termination. -/

open Filter Set MathlibExt.Analysis.Numerical.LocalFixedPointIteration
open scoped Topology

private noncomputable def reflectedHalf (x : ℝ) : ℝ := -(1 / 2 : ℝ) * x

private theorem reflectedHalf_iterate (k : ℕ) (x : ℝ) :
    (reflectedHalf^[k]) x = (-(1 / 2 : ℝ)) ^ k * x := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, pow_succ', reflectedHalf, mul_assoc]

/-- A reflecting contraction has derivative `-1/2`, but its absolute error ratio tends to `1/2`.
The starting point is strictly positive, and no iterate ever hits zero. -/
example : ∃ x : ℝ, 0 < x ∧
    Tendsto (fun k : ℕ => |(reflectedHalf^[k + 1]) x| / |(reflectedHalf^[k]) x|)
      atTop (𝓝 (1 / 2 : ℝ)) := by
  have hc : ContDiffOn ℝ 2 reflectedHalf (Ioo (-1) 1) := by
    unfold reflectedHalf
    fun_prop
  have hder : deriv reflectedHalf 0 = -(1 / 2 : ℝ) := by
    have h : HasDerivAt reflectedHalf (-(1 / 2 : ℝ) * 1) 0 :=
      (hasDerivAt_id (0 : ℝ)).const_mul (-(1 / 2 : ℝ))
    simpa only [mul_one] using h.deriv
  have hfix : reflectedHalf 0 = 0 := by simp [reflectedHalf]
  have hL : |deriv reflectedHalf 0| < (3 / 4 : ℝ) := by rw [hder]; norm_num
  obtain ⟨r, hr, _, h⟩ := local_fixedPoint_iteration hc (by norm_num : (0 : ℝ) ∈ Ioo (-1) 1)
    hfix hL (by norm_num)
  have hx₀ : 0 < r / 2 := by positivity
  have hx : r / 2 ∈ Icc (0 - r) (0 + r) := ⟨by linarith, by linarith⟩
  have hne (k : ℕ) : (reflectedHalf^[k]) (r / 2) ≠ 0 := by
    rw [reflectedHalf_iterate]
    exact mul_ne_zero (pow_ne_zero k (by norm_num)) hx₀.ne'
  refine ⟨r / 2, hx₀, ?_⟩
  simpa [hder] using (h _ hx).2.2 hne

/-- The convergence conclusion also applies to a nonzero starting point whose first
iterate is exactly the fixed point. It does not require nontermination. -/
example : ∃ x : ℝ, x ≠ 0 ∧
    (∀ k : ℕ, ((fun _ : ℝ => (0 : ℝ))^[k + 1]) x = 0) ∧
    Tendsto (fun k : ℕ => ((fun _ : ℝ => (0 : ℝ))^[k]) x) atTop (𝓝 0) := by
  have hc : ContDiffOn ℝ 2 (fun _ : ℝ => (0 : ℝ)) (Ioo (-1) 1) := contDiffOn_const
  have hL : |deriv (fun _ : ℝ => (0 : ℝ)) 0| < (1 / 2 : ℝ) := by norm_num
  obtain ⟨r, hr, _, h⟩ := local_fixedPoint_iteration hc (by norm_num : (0 : ℝ) ∈ Ioo (-1) 1)
    rfl hL (by norm_num)
  have hx₀ : 0 < r / 2 := by positivity
  have hx : r / 2 ∈ Icc (0 - r) (0 + r) := ⟨by linarith, by linarith⟩
  exact ⟨r / 2, hx₀.ne', fun k => by rw [Function.iterate_succ_apply'], (h _ hx).2.1⟩
