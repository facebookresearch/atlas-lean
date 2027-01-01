/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.AgeProfile
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# A persistent initial tail in the recidivism model

The relapse coefficient exceeds the transmission rate. All cohorts born before time zero
remain infectious, while all later cohorts stay susceptible. Thus convergence at each age
holds even though the infectious proportion still attains one at every time.
-/

open Domains.Biology.Epidemiology.AgeProfile Filter Topology MeasureTheory Set

noncomputable section

namespace DomainsTest.Biology.Epidemiology.AgeProfile

private def rates : Model where
  β := fun _ => 0
  μ := fun _ => 1
  ϕ := fun _ => 0
  γ := fun _ => 0
  ρ := fun _ => 1
  c := fun _ => 1
  coeff := by
    intro f hf
    simp only [mem_insert_iff, mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> simp [continuousOn_const]
  activity := by simp

private def infected : Profile := fun t a => if t < a then 1 else 0
private def susceptible : Profile := fun t a => 1 - infected t a

example (t : ℝ) : infected t (t + 1) = 1 := by simp [infected]

example (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (fun t => infected t a) atTop (𝓝 0) ∧
    Tendsto (fun t => susceptible t a) atTop (𝓝 1) := by
  have hraw : rates.raw = fun x => Real.exp (-x) := by
    ext x
    simp [Model.raw, rates]
  have hint : IntegrableOn rates.raw (Ici 0) := by
    rw [hraw, integrableOn_Ici_iff_integrableOn_Ioi]
    exact integrableOn_exp_neg_Ioi 0
  have hmass : (∫ x in Ici (0 : ℝ), rates.raw x) = 1 := by
    rw [hraw, integral_Ici_eq_integral_Ioi, integral_exp_neg_Ioi_zero]
  have hc : rates.cum = fun _ => 0 := by ext; simp [Model.cum, rates]
  have hs : rates.sol susceptible infected (fun _ _ => 0) := by
    intro t ht
    refine ⟨by simp [susceptible, infected, not_lt.mpr ht], by simp [infected, not_lt.mpr ht],
      rfl, ?_, ?_⟩
    · have hp : IntegrableOn rates.density (Ici 0) := hint.integrable.div_const _
      have he : (fun x => infected t x * rates.density x) = (Ioi t).indicator rates.density := by
        ext x
        simp [infected, indicator, ite_mul]
      rw [he]
      exact hp.indicator measurableSet_Ioi
    · intro x _
      by_cases h : t < x <;>
        simp [susceptible, infected, Model.char, rates, h, continuousOn_const,
          hasDerivWithinAt_const]
  have h := rates.converges hint (by rw [hmass]; exact zero_lt_one) (by simp [hc])
    (by simp [Model.RC, hc]) _ _ _ hs a ha
  exact ⟨h.1, h.2.2⟩

end DomainsTest.Biology.Epidemiology.AgeProfile
