/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.MinimaxCentralDifference
import MathlibExt.Analysis.Calculus.DerivativeLimitRationalDiscontinuities
import Mathlib.Tactic.NormNum.RealSqrt

open Set Filter MathlibExt.DifferentiationRecovery
open scoped Topology NNReal

-- With exact values, a constant derivative is recovered exactly at any positive step.
example {f : ℝ → ℝ} {d : ℝ} (hf : ∀ t, HasDerivAt f d t) (x : ℝ) {h : ℝ} (hh : 0 < h) :
    (f (x+h) - f (x-h))/(2*h) = d := by
  have H := noisy_central_difference_bound (g := fun _ ↦ d) (x := x) (δ := 0) hf
    (LipschitzWith.const d) hh
    (u := f (x-h)) (v := f (x+h)) (by simp) (by simp)
  exact sub_eq_zero.mp (by simpa using H)

-- No nonlinear two-sample rule beats 5/2 at unit step with derivative Lipschitz constant
-- at most three and noise one.
example {R : ℝ → ℝ → ℝ} {e : ℝ}
    (H : ∀ (f g : ℝ → ℝ) (u v : ℝ), (∀ t, HasDerivAt f (g t) t) → LipschitzWith 3 g →
      |u - f (-1)| ≤ 1 → |v - f 1| ≤ 1 → |R u v - g 0| ≤ e) : 5/2 ≤ e := by
  have h := (isLeast_two_sample_derivative_error 3 0 (h := 1) (δ := 1) (by norm_num)
    (by norm_num)).2 (show e ∈ _ from ⟨R, by simpa using H⟩)
  norm_num at h ⊢; exact h

-- Derivative Lipschitz constant at most two and noise one give optimal radius one and
-- worst-case error two.
example (x : ℝ) : ∃ R : ℝ → ℝ → ℝ, ∀ (f g : ℝ → ℝ) (u v : ℝ),
    (∀ t, HasDerivAt f (g t) t) → LipschitzWith 2 g → |u - f (x-1)| ≤ 1 →
    |v - f (x+1)| ≤ 1 → |R u v - g x| ≤ 2 := by
  have H := (achieves_optimal_error_iff_radius (K := 2) (by norm_num) x (h := 1) (δ := 1)
    (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at H ⊢; exact H

-- Under the same derivative Lipschitz bound and noise bound, at radius two the same error
-- target cannot be attained.
example (x : ℝ) : ¬∃ R : ℝ → ℝ → ℝ, ∀ (f g : ℝ → ℝ) (u v : ℝ),
    (∀ t, HasDerivAt f (g t) t) → LipschitzWith 2 g → |u - f (x-2)| ≤ 1 →
    |v - f (x+2)| ≤ 1 → |R u v - g x| ≤ 2 := by
  intro h
  have H := (achieves_optimal_error_iff_radius (K := 2) (by norm_num) x (h := 2) (δ := 1)
    (by norm_num) (by norm_num)).mp (by norm_num at h ⊢; exact h)
  norm_num at H

-- The functions in Lebl, *Basic Analysis I*, v6.3, §6.2, Ex. 6.2.21(a–c), p. 245, converge
-- uniformly to zero; their derivatives at zero tend to one. The extra calculation here is that
-- the noiseless quotients at the reciprocal sample radii are all 1/2.
example : let f (n : ℕ) (t : ℝ) := t / (1 + ((n : ℝ) * t)^2)
    TendstoUniformly f 0 atTop ∧ Tendsto (fun n ↦ deriv (f n) 0) atTop (𝓝 1) ∧
    ∀ n : ℕ, let h := 1 / ((n : ℝ) + 1)
      (f (n+1) h - f (n+1) (-h))/(2*h) = 1/2 := by
  refine ⟨Real.tendstoUniformly_div_one_add_sq, ?_, fun n ↦ ?_⟩
  · simpa using Real.abs_deriv_le_one_and_tendsto_deriv.2.1 0
  · dsimp only
    push_cast; field_simp; ring
