/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.VerticalTransmissionLeakyVaccinationStability

/-!
# Tests for global stability of the SVEIL mumps model

Positive nonzero tests for `dfe_globallyStable` and `endemic_globallyStable`, plus a negative
boundary test showing that dropping `R₀ ≤ 1` causes `dfe_globallyStable` to fail.
-/

namespace WantedExt.Biology.Epidemiology.VerticalTransmissionLeakyVaccinationWanted.Test

open Filter Topology
open Domains.Biology.Epidemiology.VerticalTransmissionLeakyVaccination

/-- Nonzero admissible parameters with `R₀ = 11 / 30 < 1` (vertical transmission `ρ = 1/2`,
vaccination `ε = 1, ε₁ = 1/2`, waning `ω = 1`, leaky susceptibility `κ = 1/2`). -/
public noncomputable def subthresholdParams : Params :=
  { μ := 1, β := 1, ρ := 1 / 2, ε := 1, ε₁ := 1 / 2, ω := 1, κ := 1 / 2,
    α := 1, γ := 1 / 2, δ₁ := 1, δ₂ := 1 }

private theorem subthresholdParams_admissible : subthresholdParams.IsAdmissible := by
  refine ⟨by norm_num [subthresholdParams], by norm_num [subthresholdParams],
    by norm_num [subthresholdParams], by norm_num [subthresholdParams],
    by norm_num [subthresholdParams], by norm_num [subthresholdParams],
    by norm_num [subthresholdParams], by norm_num [subthresholdParams],
    by norm_num [subthresholdParams], by norm_num [subthresholdParams],
    by norm_num [subthresholdParams], by norm_num [subthresholdParams],
    by norm_num [subthresholdParams], by norm_num [subthresholdParams]⟩

private theorem subthresholdParams_R0 : R0 subthresholdParams = 11 / 30 := by
  simp only [R0, RE, RI, RL, subthresholdParams]
  norm_num

/-- Positive nonzero test for `dfe_globallyStable`: for `subthresholdParams` (`R₀ = 11/30 ≤ 1`),
`dfe subthresholdParams` is Lyapunov stable and globally attractive on `feasible`. -/
public theorem dfe_globallyStable_subthreshold :
    (∀ η > 0, ∃ δ > 0, ∀ x : ℝ → State, IsSolution subthresholdParams x → x 0 ∈ feasible →
      ‖x 0 - dfe subthresholdParams‖ < δ → ∀ t, 0 ≤ t →
        ‖x t - dfe subthresholdParams‖ < η) ∧
    ∀ x : ℝ → State, IsSolution subthresholdParams x → x 0 ∈ feasible →
      Tendsto x atTop (𝓝 (dfe subthresholdParams)) :=
  dfe_globallyStable subthresholdParams_admissible (by rw [subthresholdParams_R0]; norm_num)

/-- Nonzero admissible parameters with `ρ = 0`, `ε₁ = 0`, `ε = 1 > 0`, `γ = 1/2 ∈ (0, 1)`,
and `R₀ = 5 / 3 > 1`. -/
public noncomputable def supercriticalParams : Params :=
  { μ := 1, β := 4, ρ := 0, ε := 1, ε₁ := 0, ω := 1, κ := 1 / 2,
    α := 1, γ := 1 / 2, δ₁ := 0, δ₂ := 0 }

private theorem supercriticalParams_admissible : supercriticalParams.IsAdmissible := by
  refine ⟨by norm_num [supercriticalParams], by norm_num [supercriticalParams],
    by norm_num [supercriticalParams], by norm_num [supercriticalParams],
    by norm_num [supercriticalParams], by norm_num [supercriticalParams],
    by norm_num [supercriticalParams], by norm_num [supercriticalParams],
    by norm_num [supercriticalParams], by norm_num [supercriticalParams],
    by norm_num [supercriticalParams], by norm_num [supercriticalParams],
    by norm_num [supercriticalParams], by norm_num [supercriticalParams]⟩

private theorem supercriticalParams_R0 : R0 supercriticalParams = 5 / 3 := by
  simp only [R0, RE, RI, RL, supercriticalParams]
  norm_num

/-- Positive nonzero test for `endemic_globallyStable`: for `supercriticalParams`
(`R₀ = 5/3 > 1`), the unique endemic equilibrium `x⋆` is Lyapunov stable and globally attractive
on `{x ∈ feasible | E + I + L > 0}`. -/
public theorem endemic_globallyStable_supercritical :
    ∃ xstar ∈ feasible, field supercriticalParams xstar = 0 ∧
      0 < xstar (Sum.inl (Sum.inl 0)) ∧
      (∀ η > 0, ∃ δ > 0, ∀ x : ℝ → State, IsSolution supercriticalParams x →
        x 0 ∈ feasible → ‖x 0 - xstar‖ < δ → ∀ t, 0 ≤ t → ‖x t - xstar‖ < η) ∧
      ∀ x : ℝ → State, IsSolution supercriticalParams x → x 0 ∈ feasible →
        0 < x 0 (Sum.inl (Sum.inl 0)) + x 0 (Sum.inl (Sum.inr 0)) +
          x 0 (Sum.inl (Sum.inr 1)) →
        Tendsto x atTop (𝓝 xstar) := by
  have hR : 1 < R0 supercriticalParams := by rw [supercriticalParams_R0]; norm_num
  obtain ⟨xstar, ⟨hxstar, hf, hE⟩, _⟩ :=
    existsUnique_endemic supercriticalParams_admissible hR
  have hstab := endemic_globallyStable supercriticalParams_admissible rfl rfl
    (by norm_num [supercriticalParams]) (by norm_num [supercriticalParams])
    (by norm_num [supercriticalParams]) hR hxstar hf hE
  exact ⟨xstar, hxstar, hf, hE, hstab.1, hstab.2⟩

/-- Negative boundary test: dropping only `R₀ ≤ 1` invalidates `dfe_globallyStable`. For
`supercriticalParams` (`R₀ = 5 / 3 > 1`), `dfe_unstable` gives `η > 0` such that arbitrarily
close to `dfe` in `feasible`, some forward solution escapes `η` from `dfe`. -/
public theorem dfe_not_globallyStable_supercritical :
    ¬ (∀ η > 0, ∃ δ > 0, ∀ x : ℝ → State, IsSolution supercriticalParams x →
      x 0 ∈ feasible → ‖x 0 - dfe supercriticalParams‖ < δ →
      ∀ t, 0 ≤ t → ‖x t - dfe supercriticalParams‖ < η) := by
  intro hstab
  have hR : 1 < R0 supercriticalParams := by rw [supercriticalParams_R0]; norm_num
  obtain ⟨η, hη, hesc⟩ := dfe_unstable supercriticalParams_admissible hR
  obtain ⟨δ, hδ, hball⟩ := hstab η hη
  obtain ⟨x, hx_sol, hx0, hδ_x, t, ht, hesc_t⟩ := hesc δ hδ
  have := hball x hx_sol hx0 hδ_x t ht
  linarith

end WantedExt.Biology.Epidemiology.VerticalTransmissionLeakyVaccinationWanted.Test