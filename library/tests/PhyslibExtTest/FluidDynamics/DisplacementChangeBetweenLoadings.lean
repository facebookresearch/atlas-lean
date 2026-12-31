/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.FluidDynamics.DisplacementChangeBetweenLoadings
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Tests for `displacement_change_between_loadings` -/

open WantedExt.Physics
open scoped NNReal

-- Adding 250 kg in freshwater (ρ = 1000, g = 9.8) increases submerged volume by 0.25 m³.
example :
    let V₀ : ℝ≥0 := ⟨1 / 2, by norm_num⟩
    let V₁ : ℝ≥0 := ⟨3 / 4, by norm_num⟩
    (1000 : ℝ) * (V₀ : ℝ) = 500 ∧ (1000 : ℝ) * (V₁ : ℝ) = 750 ∧
    (V₁ : ℝ) - (V₀ : ℝ) = (250 : ℝ) / 1000 ∧ V₀ < V₁ := by
  intro V₀ V₁
  obtain ⟨h0, h1, _, hadd, _⟩ := displacement_change_between_loadings
    (ρ := 1000) (g := 9.8) (M₀ := 500) (M₁ := 750) (V₀ := V₀) (V₁ := V₁)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [show (V₀ : ℝ) = 1 / 2 from rfl])
    (by norm_num [show (V₁ : ℝ) = 3 / 4 from rfl])
  obtain ⟨hstep, hlt⟩ := hadd 250 (by norm_num) (by norm_num)
  exact ⟨h0, h1, hstep, hlt⟩

-- Unloading yields a negative signed volume change.
example :
    let V₀ : ℝ≥0 := ⟨1, by norm_num⟩
    let V₁ : ℝ≥0 := ⟨4 / 5, by norm_num⟩
    (V₁ : ℝ) - (V₀ : ℝ) = -(1 / 5 : ℝ) := by
  intro V₀ V₁
  have hdiff := (displacement_change_between_loadings
    (ρ := 1000) (g := 9.81) (M₀ := 1000) (M₁ := 800) (V₀ := V₀) (V₁ := V₁)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [show (V₀ : ℝ) = 1 from rfl])
    (by norm_num [show (V₁ : ℝ) = 4 / 5 from rfl])).2.2.1
  rw [hdiff]
  norm_num

-- Relocating a load without changing total mass preserves submerged volume.
example (V₀ V₁ : ℝ≥0)
    (h₀ : (1025 : ℝ) * 1.62 * (V₀ : ℝ) - 2050 * 1.62 = 0)
    (h₁ : (1025 : ℝ) * 1.62 * (V₁ : ℝ) - 2050 * 1.62 = 0) :
    V₁ = V₀ := by
  exact (displacement_change_between_loadings
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₀ h₁).2.2.2.2 rfl

-- Gravity cancels cleanly: changing g leaves the volume difference equal to m / ρ.
example (g m : ℝ) (hg : 0 < g) (hm : 0 < m) (V₀ V₁ : ℝ≥0)
    (h₀ : (1025 : ℝ) * g * (V₀ : ℝ) - 500 * g = 0)
    (h₁ : (1025 : ℝ) * g * (V₁ : ℝ) - (500 + m) * g = 0) :
    (V₁ : ℝ) - (V₀ : ℝ) = m / 1025 ∧ V₀ < V₁ := by
  exact (displacement_change_between_loadings
    (by norm_num) hg (by norm_num) (by linarith) h₀ h₁).2.2.2.1 m hm rfl
