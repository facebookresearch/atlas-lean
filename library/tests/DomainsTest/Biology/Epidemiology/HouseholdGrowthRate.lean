/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.HouseholdGrowthRate

/-!
# Tests for household growth rates

Uniform individual intervals on the unit interval, with households of at most two members.
-/

open MeasureTheory Finset Real
open scoped ENNReal NNReal
open WantedExt.Biology.Epidemiology
open MathlibExt.Biology.Epidemiology.EulerLotka
open Domains.Biology.Epidemiology.ReedFrostHousehold

namespace DomainsTest.Biology.Epidemiology.HouseholdGrowthRate

private noncomputable def w : ℝ → ℝ := (Set.Icc 0 1).indicator (fun _ => 1)

private lemma hw (x : ℝ) (_ : 0 ≤ x) : 0 ≤ w x :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) x

private lemma hw1 : ∫ x in Set.Ici (0 : ℝ), w x = 1 := by
  rw [w, setIntegral_indicator measurableSet_Icc,
    Set.inter_eq_self_of_subset_right Set.Icc_subset_Ici_self]
  simp [Real.volume_real_Icc]

-- In a one-person household with unit outward reproduction, constant incidence solves renewal.
example : reproductionNumber (generationIntervalMeasure w) 0 = 1 := by
  have hk : ∑ _i ∈ Icc 1 (1 : ℕ), (1 : ℝ) = 1 := by simp
  have h := household_reproduction_from_growth_rate 1 (fun _ => 1) 0 (fun _ => zero_le_one)
    hk w hw hw1 1 zero_le_one
  have hμ : ∑ i ∈ Icc 1 1, generationMean 1 (fun _ => 1) 0 i = 1 := by
    simpa using generationMean_one 0 (fun _ => zero_le_one) hk
  have hmass := h.2.1
  rw [hμ, one_mul] at hmass
  have hgrowth := h.2.2.2.2.2.2 0 1 one_pos (fun _ => by
    simp only [zero_mul, exp_zero, integral_const, smul_eq_mul, mul_one, hmass])
  exact (hgrowth.2.2.2.2 hμ).2.symm

-- A zero outward rate does not prevent normalization of the household interval law.
example (ρ : ℕ → ℝ≥0) :
    let g := generationIntervalMeasure w
    let a := generationMean 2 (fun _ => 1 / 2) ρ 2
    IsProbabilityMeasure (ENNReal.ofReal (1 + a)⁻¹ • (g + ENNReal.ofReal a • g.convPow 2)) := by
  have hs : Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  have hk : ∑ _i ∈ Icc 1 (2 : ℕ), (1 / 2 : ℝ) = 1 := by norm_num [hs]
  have h := household_reproduction_from_growth_rate 2 (fun _ => 1 / 2) ρ (fun _ => by norm_num)
    hk w hw hw1 0 le_rfl
  have h1 := generationMean_one ρ (fun _ => by norm_num) hk
  have hp : SFinite (generationIntervalMeasure w) := by
    unfold generationIntervalMeasure
    infer_instance
  simpa [hs, h1, Measure.convPow_one, -one_div] using h.2.2.1

end DomainsTest.Biology.Epidemiology.HouseholdGrowthRate
