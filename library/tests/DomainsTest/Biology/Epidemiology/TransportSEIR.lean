/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.TransportSEIRGrowthRate
import Mathlib.Tactic

/-! # The transport SEIR model with constant data

Exposure and infectiousness last one unit of time, nobody leaves a compartment earlier, the
contact intensity is `1` and the infectiousness is constant `1`. Then the growth rate is `0`
(the critical case), the densities move along characteristics, the exponential profiles are
constant, and an observable concentrated at a single time since infection has log-rate `0`.
-/

namespace DomainsTest.Biology.Epidemiology.TransportSEIR

open Domains.Biology.Epidemiology.TransportSEIR MeasureTheory Set Real Filter Topology
open Domains.Biology.Ecology.KeyfitzEntropy (survival)

-- Nobody leaves a compartment before its maximal duration.
private def K0 : Hazard where
  rate := fun _ => 0
  measurable_rate := measurable_const
  rate_nonneg := fun _ => le_rfl
  bddAbove_rate := ⟨0, fun _ => le_rfl⟩

private noncomputable def P : Params where
  xE := 1
  xI := 1
  μ := 1
  KE := K0
  KI := K0
  ψ := fun _ => 1
  xE_pos := one_pos
  xI_pos := one_pos
  μ_pos := one_pos
  measurable_ψ := measurable_const
  ψ_nonneg := fun _ => zero_le_one
  bddAbove_ψ := ⟨1, fun _ => le_rfl⟩
  ψ_not_ae_zero := by
    intro h
    have h0 : ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)), False := by
      filter_upwards [h] with x hx
      exact one_ne_zero hx
    have h1 : volume.restrict (Icc (0 : ℝ) 1) = 0 := ae_eq_bot.1 (eventually_false_iff_eq_bot.1 h0)
    have h2 := congrArg (fun μ : Measure ℝ => μ univ) h1
    simp [Real.volume_Icc] at h2

private theorem rate_K0 : K0.rate = fun _ => 0 := rfl

private theorem survival_zero (x : ℝ) : survival (fun _ => (0 : ℝ)) x = 1 := by
  simp [survival]

-- The growth equation `μΨ(λ)G(λ) = 1` holds at `λ = 0`, so the growth rate is `0`.
private theorem growthRate_P : growthRate P = 0 := by
  refine ((eq_growthRate_iff P 0).1 ?_).symm
  rw [infectiousLaplace_eq, exposureLaplace_eq]
  simp [P, profile_eq, survival_zero, rate_K0]

-- With no exit before the maximal duration the profiles are constant.
private theorem profile_P (r x : ℝ) : profile K0 r x = exp (-(r * x)) := by
  rw [profile_eq, rate_K0, survival_zero, mul_one]

-- Before time `t` since entry the density at time `t` came in through the inflow, later it is
-- the initial density transported.
example (w b : ℝ → ℝ) : transport K0 w b 2 1 = b 1 := by
  norm_num [transport_eq, rate_K0, survival_zero]

example (w b : ℝ → ℝ) : transport K0 w b 1 3 = w 2 := by
  norm_num [transport_eq, rate_K0, survival_zero]

-- The eigenpair of the theorem: at rate `0` the exponential profiles are constant `1`, the
-- densities stay equal to them, and an observable at time since infection `1 / 2` has log-rate
-- `0`.
example :
    IsSolution P (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) ∧
      Tendsto (fun t => log (∫ x, transport P.KI (fun _ => 1) (fun _ => 1) t x
        ∂(Measure.dirac (1 / 2 : ℝ))) / t) atTop (𝓝 0) := by
  have h := perronFrobenius_comparison_logRate P
  simp only [growthRate_P] at h
  obtain ⟨⟨-, -, hsol, -, -⟩, -, huniv⟩ := h
  have hE : ∀ x, P.μ * infectiousLaplace P 0 * profile P.KE 0 x = 1 := by
    have h0 := (eq_growthRate_iff P 0).2 growthRate_P.symm
    have hG : exposureLaplace P 0 = 1 := by
      rw [exposureLaplace_eq]
      simp [P, profile_eq, survival_zero, rate_K0]
    intro x
    rw [hG, mul_one] at h0
    simp only [P, profile_P] at h0 ⊢
    simp [h0]
  have hI : ∀ x, profile P.KI 0 x = 1 := fun x => by simp [P, profile_P]
  have hI' : profile P.KI 0 = fun _ => 1 := funext hI
  simp only [hE, hI, hI', zero_mul, exp_zero, mul_one] at hsol huniv
  refine ⟨hsol, ?_⟩
  have := (huniv 1 1 0 (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1)
    (Measure.dirac (1 / 2 : ℝ)) one_pos one_pos le_rfl hsol
    (fun x hx => by simp [transport_eq, P, rate_K0, survival_zero])
    (fun x hx => by simp [transport_eq, P, rate_K0, survival_zero]) ?_ ?_).2
  · exact this
  · rw [Measure.dirac_apply' _ measurableSet_Icc.compl]
    simp [P]
    norm_num
  · exact Measure.dirac_ne_zero

end DomainsTest.Biology.Epidemiology.TransportSEIR
