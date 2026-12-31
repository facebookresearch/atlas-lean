/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Trade.MelitzSurvivalCutoff
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.NormNum

/-!
# Checks for the Melitz survival cutoff

For uniform productivity on (1, 2], integration at the lower endpoint gives J(1) = 1/2.
A separate point mass tests a tie and the zero plateau above the last productivity.
The last two checks cover unbounded support and a comparison between two markets.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology
open WantedExt.Economics.MelitzIndustryEquilibriumWanted
open Domains.Economics.Trade.MelitzSurvivalCutoff

-- With elasticity 2, fixed cost 2 and entry cost 1, the pair is (1, 2).
-- At input price 3 this makes expected operating profit equal to 3.
example :
    let G := (volume : Measure ℝ).restrict (Ioc 1 2)
    (∀ z : ℝ × ℝ, (0 < z.1 ∧ 2 * entryIntegral 2 G z.1 = 1 ∧ z.2 = 2 * z.1 ^ (1 - (2 : ℝ))) ↔
      z = (1, 2)) ∧ (∫ φ in Ici 1, melitzProfit 6 3 2 2 φ ∂G) = 3 := by
  intro G
  let : IsProbabilityMeasure G := by
    constructor
    change volume.restrict (Ioc (1 : ℝ) 2) univ = 1
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    norm_num
  let g : ℝ → ℝ≥0∞ := (Ioc (1 : ℝ) 2).indicator 1
  have hgm : AEMeasurable g volume := by
    exact ((measurable_const (a := (1 : ℝ≥0∞))).indicator measurableSet_Ioc).aemeasurable
  have hG : G = volume.withDensity g := (withDensity_indicator_one measurableSet_Ioc).symm
  have hg : ∀ φ : ℝ, φ ≤ 0 → g φ = 0 := by
    intro φ hφ
    have hx : φ ∉ Ioc (1 : ℝ) 2 := fun h => (hφ.trans zero_le_one).not_gt h.1
    exact indicator_of_notMem hx _
  have hm : Integrable (fun φ : ℝ => φ ^ ((2 : ℝ) - 1)) G := by
    change IntegrableOn (fun φ : ℝ => φ ^ ((2 : ℝ) - 1)) (Ioc 1 2) volume
    exact (Real.continuous_rpow_const (sub_nonneg.mpr one_le_two)).integrableOn_Ioc
  have hJ : entryIntegral 2 G 1 = 1 / 2 := by
    have hs : Ioc (1 : ℝ) 2 ⊆ Ici 1 := fun _ hx => hx.1.le
    have he : G.restrict (Ici 1) = G := by
      change (volume.restrict (Ioc (1 : ℝ) 2)).restrict (Ici 1) = volume.restrict (Ioc 1 2)
      rw [Measure.restrict_restrict measurableSet_Ici, inter_eq_self_of_subset_right hs]
    have hx : IntervalIntegrable (fun x : ℝ => x) volume 1 2 :=
      continuous_id.intervalIntegrable _ _
    have h₁ : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 1 2 :=
      continuous_const.intervalIntegrable _ _
    rw [entryIntegral, he]
    simp only [div_one, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    change (∫ φ in Ioc (1 : ℝ) 2, φ - 1) = 1 / 2
    rw [← intervalIntegral.integral_of_le one_le_two, intervalIntegral.integral_sub hx h₁,
      integral_id, integral_one]
    norm_num
  have he : 2 * entryIntegral 2 G 1 = 1 := by
    rw [hJ]
    norm_num
  constructor
  · have hu := survival_cutoff (σ := 2) (f := 2) (fE := 1)
      (by norm_num) (by norm_num) zero_lt_one g hgm hG hg hm
    intro z
    constructor
    · intro hz
      exact hu.unique hz ⟨zero_lt_one, he, by norm_num⟩
    · rintro rfl
      exact ⟨zero_lt_one, he, by norm_num⟩
  · have h := (entry_conditions_iff (σ := 2) (G := G) (w := 3) (B := 6) (f := 2)
      (fE := 1) (c := 1) (by norm_num) zero_lt_one).mpr ⟨he, by norm_num⟩
    simpa only [mul_one] using h.2

-- The atom at the cutoff contributes zero. An entry cost of zero would allow many roots.
example :
    entryIntegral 3 (Measure.dirac 2) 1 = 3 ∧
      ∀ c : ℝ, 2 ≤ c → entryIntegral 3 (Measure.dirac 2) c = 0 := by
  constructor
  · rw [entryIntegral, setIntegral_dirac]
    norm_num
  · intro c hc
    rw [entryIntegral, setIntegral_dirac]
    rcases hc.eq_or_lt with rfl | h
    · norm_num
    · exact ite_eq_right (mt mem_Ici.mp h.not_ge)

-- Positive tail mass at every positive cutoff gives strict decrease everywhere on that domain.
example {σ : ℝ} {G : Measure ℝ} [IsProbabilityMeasure G] (hσ : 1 < σ)
    (hφ : ∀ᵐ φ ∂G, 0 < φ) (hm : Integrable (fun φ : ℝ => φ ^ (σ - 1)) G)
    (htail : ∀ a : ℝ, 0 < a → G (Iic a) < 1) :
    StrictAntiOn (entryIntegral σ G) (Ioi 0) ∧
      Tendsto (entryIntegral σ G) (𝓝[>] 0) atTop ∧ Tendsto (entryIntegral σ G) atTop (𝓝 0) := by
  obtain ⟨_, _, _, hs, hzero, hinf⟩ := entryIntegral_properties hσ hφ hm
  refine ⟨?_, hzero, hinf⟩
  intro a ha b _ hab
  exact hs a b ha hab (htail a ha)

-- Changing expenditure, factor supply and the price level leaves normalized demand unchanged.
example {σ f fE : ℝ} {G : Measure ℝ} [IsProbabilityMeasure G]
    (hσ : 1 < σ) (hf : 0 < f) (hfE : 0 < fE) (g : ℝ → ℝ≥0∞) (hgm : AEMeasurable g volume)
    (hG : G = volume.withDensity g) (hg : ∀ φ : ℝ, φ ≤ 0 → g φ = 0)
    (hm : Integrable (fun φ : ℝ => φ ^ (σ - 1)) G)
    {w₁ X₁ P₁ c₁ E₁ M₁ L₁ R₁ profit₁ w₂ X₂ P₂ c₂ E₂ M₂ L₂ R₂ profit₂ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h₁ : melitzEquilibriumConditions σ w₁ X₁ P₁ f fE G c₁ E₁ M₁ L₁ R₁ profit₁)
    (h₂ : melitzEquilibriumConditions σ w₂ X₂ P₂ f fE G c₂ E₂ M₂ L₂ R₂ profit₂) :
    c₁ = c₂ ∧
    melitzProfitShift σ w₁ (cesDemandShift X₁ P₁ σ) * w₂ =
      melitzProfitShift σ w₂ (cesDemandShift X₂ P₂ σ) * w₁ := by
  obtain ⟨hc, hd⟩ :=
    cutoff_independent_of_market_size hσ hf hfE g hgm hG hg hm hw₁ hw₂ hc₁ hc₂ h₁ h₂
  exact ⟨hc, (div_eq_div_iff hw₁.ne' hw₂.ne').mp hd⟩
