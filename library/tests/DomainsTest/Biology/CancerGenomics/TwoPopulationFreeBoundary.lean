/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.TwoPopulationFreeBoundary
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Tests for the two-population free-boundary model

The assumptions of the existence and travelling-wave theorems hold for the force
`F_l(r) = (1 / r - 1)₊` (so that `F_l(1/ρ) = (ρ - 1)₊` and `D_l = 1 / η_l` above `ρ_l^eq = 1`) with
`ρ_A^eq = ρ_B^eq = 1`, `η_A = η_B = 1`, `ρ^M = 2`, `s₀ = 0` and
the growth rate `G(ρ) = exp (-1 / (2 - ρ))` for `ρ < 2` and `0` otherwise, and the initial data
`ρ_A⁰ = ρ_B⁰ = 1` are admissible, so that the hypotheses of the statements are satisfiable.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff
open Domains.Biology.CancerGenomics.TwoPopulationFreeBoundary

namespace DomainsTest.Biology.CancerGenomics.TwoPopulationFreeBoundary

/-- The force `F(r) = (1/r - 1)₊` of the inter-cell distance: `F(1/ρ) = (ρ - 1)₊`. -/
noncomputable def repulsion (r : ℝ) : ℝ := max (1 / r - 1) 0

/-- The growth rate `G(ρ) = exp (-1 / (2 - ρ))` for `ρ < 2`, and `0` otherwise. -/
noncomputable def growth (ρ : ℝ) : ℝ := expNegInvGlue (2 - ρ)

theorem repulsion_inv {ρ : ℝ} : repulsion (1 / ρ) = max (ρ - 1) 0 := by
  unfold repulsion
  simp

theorem deriv_repulsion_of_pos {r : ℝ} (h0 : 0 < r) (h : r < 1) :
    deriv repulsion r = -(r ^ 2)⁻¹ := by
  have hev : repulsion =ᶠ[𝓝 r] fun x => 1 / x - 1 := by
    filter_upwards [Ioo_mem_nhds h0 h] with x hx
    unfold repulsion
    exact max_eq_left (by rw [sub_nonneg, le_div_iff₀ hx.1]; linarith [hx.2])
  rw [hev.deriv_eq]
  have h' : HasDerivAt (fun x : ℝ => 1 / x - 1) (-(r ^ 2)⁻¹) r := by
    simpa [one_div] using (hasDerivAt_inv h0.ne').sub_const 1
  exact h'.deriv

theorem deriv_repulsion_of_gt {r : ℝ} (h : 1 < r) : deriv repulsion r = 0 := by
  have hev : repulsion =ᶠ[𝓝 r] fun _ => 0 := by
    filter_upwards [Ioi_mem_nhds h] with x hx
    unfold repulsion
    exact max_eq_right (by rw [sub_nonpos, div_le_one (by linarith [mem_Ioi.1 hx])]; exact hx.le)
  rw [hev.deriv_eq]
  simp

theorem diffusion_repulsion {ρ : ℝ} (h : 1 < ρ) : diffusion 1 repulsion ρ = 1 := by
  have h0 : 0 < ρ := by linarith
  have h1 : 1 / ρ < 1 := by rw [div_lt_one h0]; exact h
  unfold diffusion
  rw [deriv_repulsion_of_pos (by positivity) h1]
  field_simp

theorem deriv_diffusion_repulsion {ρ : ℝ} (h : 1 < ρ) : deriv (diffusion 1 repulsion) ρ = 0 := by
  have hev : diffusion 1 repulsion =ᶠ[𝓝 ρ] fun _ => 1 := by
    filter_upwards [Ioi_mem_nhds h] with x hx
    exact diffusion_repulsion hx
  rw [hev.deriv_eq]
  simp

theorem diffusion_repulsion_of_lt {ρ : ℝ} (h0 : 0 < ρ) (h : ρ < 1) :
    diffusion 1 repulsion ρ = 0 := by
  have h1 : 1 < 1 / ρ := by rw [lt_div_iff₀ h0]; linarith
  unfold diffusion
  rw [deriv_repulsion_of_gt h1]
  simp

/-- The force `F(r) = (1/r - 1)₊` satisfies the assumptions on the forces for `η = 1` and
`ρeq = 1`. -/
theorem repulsion_assumptions : ForceAssumptions 1 repulsion 1 where
  smooth := by
    have h : ContDiffOn ℝ 3 (fun ρ : ℝ => ρ - 1) (Ioi 1) := contDiffOn_id.sub contDiffOn_const
    refine h.congr fun ρ hρ => ?_
    have h0 : 0 < ρ := lt_trans zero_lt_one hρ
    rw [repulsion_inv]
    exact max_eq_left (by linarith [mem_Ioi.1 hρ])
  continuous_right := by
    have h : Continuous fun ρ : ℝ => max (ρ - 1) 0 := by fun_prop
    simpa only [repulsion_inv] using h.continuousWithinAt
  force_zero ρ h0 hρ := by
    rw [repulsion_inv]
    exact max_eq_right (by linarith)
  deriv_zero ρ h0 hρ := deriv_repulsion_of_gt (by rw [lt_div_iff₀ h0]; linarith)
  pos ρ hρ := by
    have h0 : 0 < ρ := lt_trans zero_lt_one hρ
    have h1 : 1 / ρ < 1 := by rw [div_lt_one h0]; exact hρ
    refine ⟨?_, ?_⟩
    · rw [repulsion_inv]
      exact lt_max_of_lt_left (by linarith)
    · rw [deriv_repulsion_of_pos (by positivity) h1]
      have : 0 < ((1 / ρ) ^ 2)⁻¹ := by positivity
      linarith
  diffusion_smooth := by
    have h : ContDiffOn ℝ 2 (fun _ : ℝ => (1 : ℝ)) (Ioi 1) := contDiffOn_const
    exact h.congr fun ρ hρ => diffusion_repulsion hρ
  diffusion_bdd R := by
    refine ⟨max 1 |diffusion 1 repulsion 1|, fun ρ hρ => ?_⟩
    rcases lt_trichotomy ρ 1 with h | h | h
    · rw [diffusion_repulsion_of_lt hρ.1 h]
      simp
    · rw [h]
      exact le_max_right _ _
    · rw [diffusion_repulsion h]
      simp
  diffusion_pos := ⟨1, one_pos, fun ρ hρ => (diffusion_repulsion hρ).ge⟩

theorem growth_smooth : ContDiff ℝ 3 growth := by
  have h : ContDiff ℝ 3 fun ρ : ℝ => expNegInvGlue (2 - ρ) :=
    (expNegInvGlue.contDiff (n := 3)).comp (contDiff_const.sub contDiff_id)
  exact h

theorem deriv_growth_neg {ρ : ℝ} (h : ρ < 2) : deriv growth ρ < 0 := by
  have hx : 0 < 2 - ρ := by linarith
  have hf : HasDerivAt (fun x : ℝ => Real.exp (-x⁻¹))
      (Real.exp (-(2 - ρ)⁻¹) * ((2 - ρ) ^ 2)⁻¹) (2 - ρ) := by
    simpa using (hasDerivAt_inv hx.ne').neg.exp
  have hev : expNegInvGlue =ᶠ[𝓝 (2 - ρ)] fun x => Real.exp (-x⁻¹) := by
    filter_upwards [Ioi_mem_nhds hx] with x hx'
    simp [expNegInvGlue, not_le.2 hx']
  have h2 : HasDerivAt (fun ρ : ℝ => 2 - ρ) (-1) ρ := by
    simpa using (hasDerivAt_id ρ).const_sub 2
  have h3 : HasDerivAt (fun x : ℝ => expNegInvGlue (2 - x))
      (Real.exp (-(2 - ρ)⁻¹) * ((2 - ρ) ^ 2)⁻¹ * -1) ρ :=
    (hf.congr_of_eventuallyEq hev).comp ρ h2
  have hg : deriv growth ρ = Real.exp (-(2 - ρ)⁻¹) * ((2 - ρ) ^ 2)⁻¹ * -1 := h3.deriv
  rw [hg]
  have : 0 < Real.exp (-(2 - ρ)⁻¹) * ((2 - ρ) ^ 2)⁻¹ := by positivity
  linarith

/-- The parameters of the test: `s₀ = 0`, `η_A = η_B = 1`, `ρ_A^eq = ρ_B^eq = 1`, `ρ^M = 2`,
the forces `repulsion` and the growth rate `growth`. -/
noncomputable def params : Params where
  s0 := 0
  ηA := 1
  ηB := 1
  ρeqA := 1
  ρeqB := 1
  ρM := 2
  FA := repulsion
  FB := repulsion
  G := growth
  ηA_pos := one_pos
  ηB_pos := one_pos
  ρeqA_pos := one_pos
  ρeqB_pos := one_pos
  ρeqA_lt_ρM := by norm_num

/-- The assumptions of the existence and travelling-wave theorems hold for the parameters
`params`. -/
example : Assumptions params where
  forceA := repulsion_assumptions
  forceB := repulsion_assumptions
  G_smooth := growth_smooth
  G_pos ρ hρ := by
    have h2 : ρ < 2 := hρ.2
    exact expNegInvGlue.pos_of_pos (by linarith)
  G_zero ρ hρ := by
    have h2 : (2 : ℝ) ≤ ρ := hρ
    exact expNegInvGlue.zero_of_nonpos (by linarith)
  G_deriv_neg ρ hρ := by
    have h2 : ρ < 2 := hρ.2
    exact deriv_growth_neg h2

/-- The derivatives of the diffusion coefficients are bounded above the equilibrium densities, the
additional hypothesis of the existence theorem. -/
example (R : ℝ) : (∃ C : ℝ, ∀ ρ ∈ Ioc params.ρeqA R, |deriv params.DA ρ| ≤ C) ∧
    ∃ C : ℝ, ∀ ρ ∈ Ioc params.ρeqB R, |deriv params.DB ρ| ≤ C := by
  have h (ρ : ℝ) (hρ : ρ ∈ Ioc 1 R) : |deriv (diffusion 1 repulsion) ρ| ≤ 0 := by
    rw [deriv_diffusion_repulsion hρ.1, abs_zero]
  exact ⟨⟨0, h⟩, ⟨0, h⟩⟩

/-- The initial data `ρ_A⁰ = ρ_B⁰ = 1` (the equilibrium densities) on `[0, 1]` and `[1, 2]` are
admissible for the parameters `params`. -/
example : InitialData params 1 2 (fun _ => 1) (fun _ => 1) where
  order := by norm_num [params]
  smoothA := contDiffOn_const
  smoothB := contDiffOn_const
  geA _ _ := le_refl _
  geB _ _ := le_refl _
  diffA := ⟨differentiableWithinAt_const _, differentiableWithinAt_const _⟩
  diffB := ⟨differentiableWithinAt_const _, differentiableWithinAt_const _⟩
  bc0 := by simp [params]
  balance := by simp [params]
  velocity := by simp [params]
  bc2 := by simp [params, repulsion]

end DomainsTest.Biology.CancerGenomics.TwoPopulationFreeBoundary
