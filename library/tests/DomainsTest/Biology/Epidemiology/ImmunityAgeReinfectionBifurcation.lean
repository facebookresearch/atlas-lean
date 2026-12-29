/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.ImmunityAgeReinfectionBifurcation
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Both bifurcation directions occur even at the endpoint `ρ = 1`, where the asymptomatic
compartment vanishes at equilibrium. -/

namespace DomainsTest.Biology.Epidemiology.ImmunityAgeReinfectionBifurcation

open Domains.Biology.Epidemiology.ImmunityAgeReinfection MeasureTheory Real Set
open WantedExt.Biology.Epidemiology.ImmunityAgeReinfectionBifurcationWanted

-- With this constant profile, choosing the susceptible rate fixes the critical scale at b.
private noncomputable def model (b : ℝ) : Params where
  Λ := 1
  α := 1 / 256
  u := 1
  μ := 1
  σ := 1
  γA := 1
  γI := 1
  ρ := 1
  θ := 1
  ε := 1
  βs := (771 / 2 - b) / 256
  βr0 := fun _ => 1

private theorem admissible {b : ℝ} (hb : b < 771 / 2) : (model b).Admissible := by
  constructor <;> norm_num [model]
  · linarith
  · exact monotoneOn_const

private theorem weight_one (b : ℝ) : (model b).reinfectionIntegral = 1 := by
  have h := integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
  norm_num at h
  simpa [Params.reinfectionIntegral, model] using h

private theorem critical_eq (b : ℝ) : (model b).criticalBeta = b := by
  rw [Params.criticalBeta, weight_one]
  norm_num [model, Params.infectivity]
  ring

private theorem coefficient_eq (b : ℝ) :
    (model b).bifurcationCoefficient = (8 / 3) *
      (b * (2 / 257 + 1 / 3) - 5 / 2 - (1 / 257) * b ^ 2 * (4 / 3)) := by
  rw [Params.bifurcationCoefficient, critical_eq, weight_one]
  have h := integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := 1) two_pos one_pos
  norm_num at h
  have hm : ∫ t in Ioi 0, exp (-t) * t = 1 := by simpa only [mul_comm] using h
  norm_num [model, Params.infectivity, hm]
  ring

-- Backward: positive latent levels occur arbitrarily close to the disease-free state below R₀ = 1.
example (η : ℝ) (hη : 0 < η) : ∃ v x, |v - (model 16).criticalBeta| < η ∧
    x.l1Dist (model 16).diseaseFreeEquilibrium < ENNReal.ofReal η ∧
    (model 16).IsEquilibrium v x ∧ x.Nonneg ∧ 0 < x.E ∧ (model 16).reproductionNumber v < 1 := by
  have hp := admissible (b := 16) (by norm_num)
  obtain ⟨m, hm, h⟩ := (transcritical_bifurcation_criticalBeta _ hp (by norm_num [critical_eq])).1
    (by norm_num [coefficient_eq])
  exact (h.backward hp hm).1 η hη

-- Forward: every sufficiently nearby equilibrium with positive latent level lies above R₀ = 1.
example : ∃ δ > 0, ∀ v x, |v - (model 1).criticalBeta| < δ →
    x.l1Dist (model 1).diseaseFreeEquilibrium < ENNReal.ofReal δ →
    (model 1).IsEquilibrium v x → 0 < x.E → 1 < (model 1).reproductionNumber v := by
  have hp := admissible (b := 1) (by norm_num)
  obtain ⟨m, hm, h⟩ := (transcritical_bifurcation_criticalBeta _ hp (by norm_num [critical_eq])).2
    (by norm_num [coefficient_eq])
  exact (h.forward hp hm).2

end DomainsTest.Biology.Epidemiology.ImmunityAgeReinfectionBifurcation
