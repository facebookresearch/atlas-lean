/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.TwoStrainGrowingSIR

/-! # Tests for the density-scaled two-strain SIR model -/

-- Concrete parameters: the endemic equilibrium of a strain with the smallest susceptible threshold
-- and its global stability, competitive exclusion when strain 2 is removed faster, the
-- disease-free equilibrium and its global stability when both thresholds are large, and the
-- density formulation for a constant population.

namespace DomainsTest.Biology.Epidemiology.TwoStrainGrowingSIR

open Filter Topology
open Domains.Biology.Epidemiology.TwoStrainGrowingSIR
open Domains.Biology.Epidemiology.NonlinearIncidenceGlobalStability (GloballyStable)

/-- Birth rate `λ = 1`, no vaccination, contact rates `β₁ = 4`, `β₂ = 2` and removal rates
`γ₁ = γ₂ = 1`, so that `x₁ = 1/2` and `x₂ = 1`. -/
noncomputable def P₁ : Params :=
  ⟨1, 0, 4, 2, 1, 1, one_pos, le_rfl, by norm_num, two_pos, zero_le_one, zero_le_one⟩

/-- The endemic equilibrium of strain 1 is `(1/2, 1/4, 0)`. -/
example : P₁.endemic₁ = ![1 / 2, 1 / 4, 0] := by
  rw [Params.endemic₁_eq, Params.threshold₁_eq]
  norm_num [P₁]

/-- Strain 1 has the smallest susceptible threshold, so its endemic equilibrium is globally
asymptotically stable for the states of the simplex with `y > 0`. -/
example : GloballyStable P₁.field simplex {p | p ∈ simplex ∧ 0 < p 1} P₁.endemic₁ := by
  refine ((P₁.dynamics.2.2.2.2.2.2.1) ?_).2.2.2
  rw [Params.threshold₁_eq, Params.threshold₂_eq]
  norm_num [P₁]

/-- Contact rates `β₁ = 4`, `β₂ = 3` and removal rates `γ₁ = 1`, `γ₂ = 2`, with `λ = 1` and no
vaccination. -/
noncomputable def P₂ : Params :=
  ⟨1, 0, 4, 3, 1, 2, one_pos, le_rfl, by norm_num, by norm_num, zero_le_one, zero_le_two⟩

/-- Since `γ₁ < γ₂` and `β₂ - β₁ = -1 < γ₂ - γ₁ = 1`, strain 2 dies out whenever strain 1 is
present. -/
example (γ : ℝ → Fin 3 → ℝ) (hγ : IsIntegralCurveOn γ (fun _ => P₂.field) (Set.Ici 0))
    (h0 : γ 0 ∈ simplex) (hy : 0 < γ 0 1) : Tendsto (fun t => γ t 2) atTop (𝓝 0) :=
  P₂.dynamics.2.2.1 (by norm_num [P₂]) (by norm_num [P₂]) γ hγ h0 hy

/-- All rates equal to `1`. -/
noncomputable def P₃ : Params :=
  ⟨1, 1, 1, 1, 1, 1, one_pos, zero_le_one, one_pos, one_pos, zero_le_one, zero_le_one⟩

/-- The disease-free equilibrium of `P₃` is `(1/2, 0, 0)`. -/
example : P₃.diseaseFree = ![1 / 2, 0, 0] := by
  rw [Params.diseaseFree_eq]
  norm_num [P₃]

/-- Both susceptible thresholds of `P₃` equal `2 ≥ 1/2`, so its disease-free equilibrium is
globally asymptotically stable. -/
example : GloballyStable P₃.field simplex simplex P₃.diseaseFree := by
  refine P₃.dynamics.2.2.2.2.2.1 ?_ ?_
  · rw [Params.threshold₁_eq]
    norm_num [P₃]
  · rw [Params.threshold₂_eq]
    norm_num [P₃]

/-- For a constant population (`λ = μ`), the proportions solve the density-scaled model. -/
example (P : Params) {S I₁ I₂ : ℝ → ℝ}
    (hS : ∀ t, HasDerivAt S (P.lam * 1 - P.β₁ * S t * (I₁ t / 1) - P.β₂ * S t * (I₂ t / 1) -
      (P.ω + P.lam) * S t) t)
    (hI₁ : ∀ t, HasDerivAt I₁ (P.β₁ * S t * (I₁ t / 1) - (P.γ₁ + P.lam) * I₁ t) t)
    (hI₂ : ∀ t, HasDerivAt I₂ (P.β₂ * S t * (I₂ t / 1) - (P.γ₂ + P.lam) * I₂ t) t) (t : ℝ) :
    HasDerivAt (fun s => ![S s / 1, I₁ s / 1, I₂ s / 1]) (P.field ![S t / 1, I₁ t / 1, I₂ t / 1])
      t :=
  P.hasDerivAt_proportions (μ := P.lam) (N₀ := 1) (N := fun _ => 1) one_pos
    (fun t => by simp) hS hI₁ hI₂ t

end DomainsTest.Biology.Epidemiology.TwoStrainGrowingSIR
