/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.ThinDerivativeRange
import Mathlib.Analysis.Calculus.Deriv.Pow

open Set Filter ThinDerivativeRange
open scoped Topology

-- Jiří Lebl, Basic Analysis II, v6.3, §8.4, Exercise 8.4.8, p. 50, https://www.jirka.org/ra/.
-- The globally equal-derivatives specialization is already in Mathlib.
example {n : ℕ} (f g : (Fin n → ℝ) → ℝ) (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (h : ∀ x, fderiv ℝ f x = fderiv ℝ g x) (h0 : f 0 = g 0) : f = g :=
  eq_of_fderiv_eq hf hg h 0 h0

-- The square and the zero function have the same value and first derivative at zero. Their
-- derivative differences cannot take only countably many values, even on an arbitrarily small ball.
example {r : ℝ} (hr : 0 < r) :
    ¬ ((fderiv ℝ (fun x : ℝ => x ^ 2)) '' Metric.ball 0 r).Countable := by
  intro hc
  let U := Metric.ball (0 : ℝ) r
  have hD : Differentiable ℝ (fun x : ℝ => x ^ 2) := by fun_prop
  have hrange : ((fun x => fderiv ℝ (fun t : ℝ => t ^ 2) x - fderiv ℝ (fun _ : ℝ => (0 : ℝ)) x)
      '' U).Countable := by simpa using hc
  have hzero : fderiv ℝ (fun t : ℝ => t ^ 2) 0 = 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).hasFDerivAt.fderiv
  have he := eqOn_of_countable_difference Metric.isOpen_ball (convex_ball _ _).isPreconnected
    hD.differentiableOn (differentiableOn_const 0) hrange (Metric.mem_ball_self hr) (by norm_num)
    (by simpa using hzero)
  have hm : r / 2 ∈ U := by
    change dist (r / 2) 0 < r; rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  have h := he hm; change (r / 2) ^ 2 = 0 at h; exact (sq_pos_of_pos (half_pos hr)).ne' h

-- On the disconnected complement of zero, two functions can agree in value and derivative at
-- one point, and have equal derivatives everywhere on the domain, yet disagree elsewhere.
private noncomputable def step (t : ℝ) : ℝ := if t < 0 then 1 else 0

private theorem step_flat {x : ℝ} (hx : x ≠ 0) : HasFDerivAt step (0 : ℝ →L[ℝ] ℝ) x := by
  rcases lt_or_gt_of_ne hx with hn | hp
  · apply (hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hn] with t ht; simp [step, ht]
  · apply (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hp] with t ht; simp [step, ht.not_gt]

example : (∀ x ∈ ({0} : Set ℝ)ᶜ, fderiv ℝ step x = 0) ∧ step 1 = 0 ∧ step (-1) ≠ 0 := by
  exact ⟨fun x hx => (step_flat (by simpa using hx)).fderiv, by norm_num [step], by norm_num [step]⟩
