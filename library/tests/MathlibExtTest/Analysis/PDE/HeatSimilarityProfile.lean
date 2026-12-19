/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.HeatSimilarityProfile

/-!
# Tests for self-similar heat profiles with two fixed endstates

* The profile equation gives `φ''(0) = 0`.
* The additive constant is the value of the profile at the origin.
* The profile is injective.
-/

namespace MathlibExtTest.Analysis.PDE.HeatSimilarityProfile

open Filter Topology ProbabilityTheory MathlibExt.Analysis.PDE.HeatSimilarityProfile

variable {u : ℝ → ℝ → ℝ} {β : ℝ}
    (hux : ∀ t > 0, ContDiff ℝ 2 (fun x => u x t))
    (hut : ∀ x, ∀ t > 0, DifferentiableAt ℝ (fun τ => u x τ) t)
    (heq : ∀ x, ∀ t > 0,
      deriv (fun τ => u x τ) t = deriv (fun y => deriv (fun y' => u y' t) y) x)
    (hself : ∀ s > 0, ∀ x, ∀ t > 0, u x t = s ^ β * u (s * x) (s ^ 2 * t))
    {L₁ L₂ : ℝ} (hL : L₁ ≠ L₂)
    (hbot : ∀ t > 0, Tendsto (fun x => u x t) atBot (𝓝 L₁))
    (htop : ∀ t > 0, Tendsto (fun x => u x t) atTop (𝓝 L₂))
include hux hut heq hself hL hbot htop

/-- The profile equation at the origin: `φ''(0) = 0`. -/
example : deriv (deriv fun ξ => u ξ 1) 0 = 0 := by
  have h := (heat_similarity_profile hux hut heq hself hL hbot htop).2.1 0
  simpa using h

/-- The additive constant is the value of the profile at the origin. -/
example : ∃ A : ℝ, A ≠ 0 ∧ ∀ ξ, u ξ 1 = A * erf (ξ / 2) + u 0 1 := by
  obtain ⟨-, -, A, B, hA, hφ⟩ := heat_similarity_profile hux hut heq hself hL hbot htop
  have hB : u 0 1 = B := by simpa [erf_zero] using hφ 0
  exact ⟨A, hA, fun ξ => by rw [hB]; exact hφ ξ⟩

/-- The profile is injective. -/
example : Function.Injective fun ξ => u ξ 1 := by
  obtain ⟨-, -, A, B, hA, hφ⟩ := heat_similarity_profile hux hut heq hself hL hbot htop
  intro ξ η h
  have h' : A * erf (ξ / 2) + B = A * erf (η / 2) + B := (hφ ξ).symm.trans (h.trans (hφ η))
  have := strictMono_erf.injective (mul_left_cancel₀ hA (add_right_cancel h'))
  linarith

end MathlibExtTest.Analysis.PDE.HeatSimilarityProfile
