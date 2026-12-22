/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.CropLocustPesticide

/-! # Tests for the crop–locust–pesticide model -/

-- Crop growth rate `2` and every other rate `1`: the field at a crop-only state, the crop
-- coordinates of the locust-free equilibrium, the existence of a coexistence equilibrium with
-- positive crop levels, and the instability of the trivial equilibrium.

namespace DomainsTest.Biology.PopulationDynamics.CropLocustPesticide

open Domains.Biology.PopulationDynamics.CropLocustPesticide

/-- Crop growth rate `2`, every other rate `1`. -/
noncomputable def P₀ : Params :=
  ⟨2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩

/-- At the crop-only state `(1/2, 0, 0, 0)` with `r = 2` and `K = σ = 1`, premature crop is at
rest: `2 · 1/2 · (1 - 1/2) - 1/2 = 0`. -/
example : field 2 ⟨1, one_pos⟩ 1 1 1 1 1 1 1 1 1 1 ![1 / 2, 0, 0, 0] 0 = 0 := by
  rw [field_apply]
  norm_num

/-- For `P₀` the crop coordinates of the locust-free equilibrium are `1/3` and `1/6`. -/
example : P₀.h * P₀.E * P₀.K * (P₀.r - P₀.σ) / (P₀.h * P₀.E * P₀.r + P₀.σ ^ 2) = 1 / 3 ∧
    P₀.K * P₀.σ ^ 2 * (P₀.r - P₀.σ) / (P₀.r * (P₀.h * P₀.E * P₀.r + P₀.σ ^ 2)) = 1 / 6 := by
  constructor <;> norm_num [P₀]

/-- `P₀` has a coexistence equilibrium whose two crop levels `C` and `M` are positive. -/
example : ∃ C M : ℝ, 0 < C ∧ 0 < M := by
  obtain ⟨C, M, hC, hM, -⟩ := (equilibria P₀).2.2.2.2.2
  exact ⟨C, M, hC, hM⟩

/-- The trivial equilibrium of `P₀` is unstable. -/
example : ∃ ε > 0, ∀ δ > 0, ∃ x₀ : Fin 4 → ℝ, ‖x₀‖ < δ ∧ ∃ T : ℝ, 0 ≤ T ∧
    ∃ x : ℝ → Fin 4 → ℝ, x 0 = x₀ ∧
      (∀ t ∈ Set.Icc 0 T, HasDerivAt x
        (field P₀.r ⟨P₀.K, P₀.K_pos⟩ P₀.σ P₀.h P₀.E P₀.β P₀.ξ P₀.μ P₀.φ P₀.γ P₀.θ P₀.θ₀ (x t)) t) ∧
      ε ≤ ‖x T‖ :=
  (unstable P₀).1.2

end DomainsTest.Biology.PopulationDynamics.CropLocustPesticide
