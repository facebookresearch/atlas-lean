/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.FluidDynamics.IdealMHD

open FluidDynamics Set
open scoped Matrix

/-- Uniform flow with arbitrary constant velocity `u` and induction `b`, positive density `ρ`
and temperature `θ`, constant potential `φ`, `γ > 1`, `R > 0` and `μ₀ > 0` solves the system
with pressure `R * ρ * θ`, zero current and electric field `-(u ⨯ₑ₃ b)`. -/
example (u b : EuclideanSpace ℝ (Fin 3)) (ρ θ φ γ R μ₀ : ℝ)
    (hρ : 0 < ρ) (hθ : 0 < θ) (hγ : 1 < γ) (hR : 0 < R) (hμ : 0 < μ₀) :
    IsIdealMHDSolution univ univ γ R μ₀ ⟨fun _ _ ↦ ρ, fun _ _ ↦ u⟩
      (fun _ _ ↦ R * ρ * θ) (fun _ _ ↦ θ) (fun _ _ ↦ φ)
      (fun _ _ ↦ b) (fun _ _ ↦ -(u ⨯ₑ₃ b)) (fun _ _ ↦ 0) := by
  refine ⟨⟨isOpen_univ, ordConnected_univ, isOpen_univ⟩, ⟨hγ, hR, hμ⟩,
    ⟨contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
      contDiffOn_const⟩, fun t _ x _ ↦ ⟨⟨hρ, mul_pos (mul_pos hR hρ) hθ, hθ⟩, ?_⟩⟩
  simp [FluidFlow.continuityResidual, FluidFlow.materialAcceleration, FluidFlow.convectiveTerm,
    FluidFlow.materialDerivative, Space.curl_const, Space.div_const, Space.grad_const]

/-- On any open `Ω`, a positive `C¹` profile `q` gives both pressure and temperature in a static
unmagnetised gas with unit density, gas constant and permeability and heat-capacity ratio two.
The potential `-q` balances the pressure gradient; no condition is needed outside `Ω`. -/
example (Ω : Set (Space 3)) (q : Space 3 → ℝ) (hΩ : IsOpen Ω) (hq : ContDiffOn ℝ 1 q Ω)
    (hpos : ∀ x ∈ Ω, 0 < q x) :
    IsIdealMHDSolution univ Ω 2 1 1 ⟨fun _ _ ↦ 1, 0⟩ (fun _ ↦ q) (fun _ ↦ q)
      (fun _ ↦ -q) 0 0 0 := by
  have h : ContDiffOn ℝ 1 (fun z : Time × Space 3 ↦ q z.2) (univ ×ˢ Ω) :=
    hq.comp contDiffOn_snd (fun _ hz ↦ hz.2)
  refine ⟨⟨isOpen_univ, ordConnected_univ, hΩ⟩, ⟨one_lt_two, one_pos, one_pos⟩,
    ⟨contDiffOn_const, contDiffOn_const, h, h, h.neg, contDiffOn_const⟩,
    fun t _ x hx ↦ ⟨⟨one_pos, hpos x hx, hpos x hx⟩, ?_⟩⟩
  simp [FluidFlow.continuityResidual, FluidFlow.materialAcceleration, FluidFlow.convectiveTerm,
    FluidFlow.materialDerivative, Space.grad_neg]

/-- The heat-capacity ratio cannot equal one, even for unit density, pressure, temperature,
gas constant and permeability with all other fields zero. -/
example : ¬ IsIdealMHDSolution univ univ 1 1 1 ⟨fun _ _ ↦ 1, 0⟩
    (fun _ _ ↦ 1) (fun _ _ ↦ 1) 0 0 0 0 := by
  intro h
  exact (lt_irrefl (1 : ℝ)) h.2.1.1
