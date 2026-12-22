/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.SeveralVariables.OffCenterBallSectionExtension

/-! Tests for extension from the open axis section of an off-center ball. -/

open WantedExt.Analysis.OffCenterBallSectionExtensionWanted

local notation "ρ" => Real.sqrt 3
local notation "U" => Metric.ball (!₂[0, 1] : EuclideanSpace ℂ (Fin 2)) 2
local notation "D" => Metric.ball (0 : ℂ) ρ

-- At the exact slice radius, the point on the axis is excluded from the ball.
example : !₂[(ρ : ℂ), 0] ∉ U := by
  intro hx
  have h : !₂[(ρ : ℂ), 0] ∈ U ∩ {x | x 1 = 0} := ⟨hx, rfl⟩
  rw [off_center_ball_section_extension.1] at h
  have hz : (ρ : ℂ) ∈ D := h.2
  simp [Metric.mem_ball, abs_of_nonneg (Real.sqrt_nonneg _)] at hz

-- Above the same boundary point, the extension is holomorphic even though `f` need not be.
example (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f D)
    (hboundary : ∀ ζ ∈ frontier D, ∀ r : ℝ, 0 < r →
      ¬∃ g : ℂ → ℂ, DifferentiableOn ℂ g (Metric.ball ζ r) ∧ Set.EqOn g f (D ∩ Metric.ball ζ r)) :
    ∃ F : EuclideanSpace ℂ (Fin 2) → ℂ, DifferentiableAt ℂ F !₂[(ρ : ℂ), 1] ∧
      F !₂[0, 0] = f 0 := by
  obtain ⟨F, hF, haxis⟩ := off_center_ball_section_extension.2 f hf hboundary
  have hin : !₂[(ρ : ℂ), 1] ∈ U := by
    rw [Metric.mem_ball, EuclideanSpace.dist_eq, Fin.sum_univ_two]
    change Real.sqrt (dist (ρ : ℂ) 0 ^ 2 + dist (1 : ℂ) 1 ^ 2) < 2
    norm_num [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)]
  exact ⟨F, hF.differentiableAt (Metric.isOpen_ball.mem_nhds hin), haxis 0 (by norm_num)⟩
