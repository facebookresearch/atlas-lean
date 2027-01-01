/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.SquareRootWaitingTimes
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

open Set Real MathlibExt.SquareRootODE
open scoped NNReal

-- Jiří Lebl, *Basic Analysis I*, v6.3, §6.3, Example 6.3.5, p. 251: both the stationary
-- trajectory and the signed quadratic solve the equation through zero, and they differ at one.
example : let q := fun t : ℝ ↦ if 0 ≤ t then t ^ 2 else -(t ^ 2)
    let z := fun _ : ℝ ↦ (0 : ℝ)
    (q 0 = 0 ∧ ∀ t, HasDerivAt q (2 * √|q t|) t) ∧
      (z 0 = 0 ∧ ∀ t, HasDerivAt z (2 * √|z t|) t) ∧ q 1 ≠ z 1 := by
  have eq : (fun t ↦ delayedSquare (some 0) t - delayedSquare (some 0) (-t)) =
      (fun t : ℝ ↦ if 0 ≤ t then t ^ 2 else -(t ^ 2)) := by
    funext t; by_cases ht : 0 ≤ t
    · simp [delayedSquare, ht]
    · have h := le_of_not_ge ht
      simp [delayedSquare, ht, max_eq_left h, max_eq_right (neg_nonneg.mpr h)]
  let P (u : ℝ → ℝ) := u 0 = 0 ∧ ∀ t, HasDerivAt u (2 * √|u t|) t
  have hp := (congrArg P eq).mp (delays_solve_sqrt_ode (some 0) (some 0))
  exact ⟨hp, by simpa [delayedSquare] using delays_solve_sqrt_ode none none, by norm_num⟩

-- The times on the two sides need not match: these waits give zero from −2 through 3.
example : let f := fun t : ℝ ↦ delayedSquare (some 3) t - delayedSquare (some 2) (-t)
    (∀ t ∈ Icc (-2 : ℝ) 3, f t = 0) ∧ f (-4) = -4 ∧ f 5 = 4 ∧
      ∀ t, HasDerivAt f (2 * √|f t|) t := by
  refine ⟨fun t ht ↦ ?_, by norm_num [delayedSquare], by norm_num [delayedSquare],
    (delays_solve_sqrt_ode (some 2) (some 3)).2⟩
  have h₁ : t - 3 ≤ 0 := by linarith [ht.2]
  have h₂ : -t - 2 ≤ 0 := by linarith [ht.1]
  norm_num [delayedSquare, max_eq_left h₁, max_eq_left h₂]

-- Observing f(1)=1 fixes the right departure at zero, irrespective of the left departure.
example {f : ℝ → ℝ} (hz : f 0 = 0) (hf : ∀ t, HasDerivAt f (2 * √|f t|) t) (h₁ : f 1 = 1) :
    ∀ t : ℝ, 0 ≤ t → f t = t ^ 2 := by
  obtain ⟨⟨l, r⟩, he, _⟩ := (sqrt_ode_iff_unique_delays f).mp ⟨hz, hf⟩
  have hl (t : ℝ) (ht : 0 ≤ t) : delayedSquare l (-t) = 0 := by
    cases l with
    | none => rfl
    | some d =>
      change (max 0 (-t - (d : ℝ))) ^ 2 = 0
      rw [max_eq_left (by linarith [d.coe_nonneg] : -t - (d : ℝ) ≤ 0)]; norm_num
  have hr (t : ℝ) (ht : 0 ≤ t) : f t = delayedSquare r t := by simpa [hl t ht] using he t
  have obs := hr 1 zero_le_one; rw [h₁] at obs
  cases r with
  | none => norm_num [delayedSquare] at obs
  | some a =>
    change 1 = (max 0 (1 - (a : ℝ))) ^ 2 at obs
    have ha : (a : ℝ) = 0 := by
      rcases le_total (1 : ℝ) a with h | h
      · rw [max_eq_left (sub_nonpos.mpr h)] at obs; norm_num at obs
      · rw [max_eq_right (sub_nonneg.mpr h)] at obs
        nlinarith [mul_nonneg a.coe_nonneg (sub_nonneg.mpr h), a.coe_nonneg]
    intro t ht; rw [hr t ht]; simp [delayedSquare, ha, max_eq_right ht]

-- The reverse classification recovers monotonicity, not just the pointwise profile.
example {f : ℝ → ℝ} (h : ∃! p : Option ℝ≥0 × Option ℝ≥0,
    ∀ t, f t = delayedSquare p.2 t - delayedSquare p.1 (-t)) : Monotone f := by
  have hd := ((sqrt_ode_iff_unique_delays f).mpr h).2
  exact monotone_of_hasDerivAt_nonneg hd (fun t ↦ by positivity)
