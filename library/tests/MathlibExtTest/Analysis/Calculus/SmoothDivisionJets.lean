/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.SmoothDivisionJets
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open SmoothDivisionJets Filter
open scoped ContDiff Topology

-- Both clauses of Lebl II, Exercise 9.1.3: the *same* quotient is nonzero at a simple zero.
example {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (h₀ : f 0 = 0) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ x, f x = x * g x) ∧ (deriv f 0 ≠ 0 → g 0 ≠ 0) := by
  have hv (k : ℕ) (hk : k < 1) : iteratedDeriv k f 0 = 0 := by
    obtain rfl : k = 0 := by omega
    exact h₀
  obtain ⟨g, ⟨hg, he⟩, -⟩ := (vanishing_iff_unique_factor hf 1).mp hv
  refine ⟨g, hg, by simpa only [pow_one] using he, ?_⟩
  have h := derivative_of_power_factor (m := 1) ((contDiff_infty.mp hg 1).contDiffAt)
  rw [← funext he] at h; simpa using fun (hn : deriv f 0 ≠ 0) => (by simpa using h) ▸ hn

-- The exponent-zero endpoint gives the original function as the unique quotient.
example : ∃! g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ ∀ x, Real.exp x = g x := by
  simpa using (vanishing_iff_unique_factor (f := Real.exp) (by fun_prop) 0).mp (by simp)

-- A unique smooth square quotient forces the value and the first derivative to vanish.
example {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (h : ∃! g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ ∀ x, f x = x ^ 2 * g x) : f 0 = 0 ∧ deriv f 0 = 0 := by
  have H := (vanishing_iff_unique_factor hf 2).mpr h
  exact ⟨H 0 (by decide), by simpa using H 1 (by decide)⟩

-- The third derivative of x²g at zero is six times the first derivative of g.
example {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    iteratedDeriv 3 (fun x => x ^ 2 * g x) 0 = 6 * deriv g 0 := by
  have H := derivative_of_power_factor (m := 2) ((contDiff_infty.mp hg 3).contDiffAt)
  norm_num [show Nat.choose 3 2 = 3 by decide, Nat.factorial] at H
  exact H

-- A smooth function whose first nonzero derivative at zero is the third has the local sign of that
-- derivative times x³.
example {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hv : ∀ k < 3, iteratedDeriv k f 0 = 0)
    (h₃ : iteratedDeriv 3 f 0 = -2) :
    ∀ᶠ x in 𝓝 (0 : ℝ), SignType.sign (f x) = SignType.sign (x ^ 3 * (-2)) := by
  simpa only [h₃] using eventually_sign hf hv (by rw [h₃]; norm_num)
