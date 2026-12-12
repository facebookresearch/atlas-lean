/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.OptimalStopping.IidThresholdProphet
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.NormNum

/-! # One-observation boundary and two independent uniform observations -/

open MeasureTheory ProbabilityTheory Set

-- Accept-all is literal, including when the sole observation is tied at zero.
example (ν : Measure ℝ) (X : Fin 1 → Unit → ℝ) :
    (1 - (1 - 1 / ((1 : ℕ) : ℝ)) ^ (1 : ℕ) : ℝ) = 1 ∧
    singleThresholdReward X (iidQuantileAcceptanceSet ν 1) () = X 0 () := by
  constructor
  · norm_num
  · simp [singleThresholdReward, iidQuantileAcceptanceSet]

private noncomputable def law : Measure ℝ := volume.restrict (Icc 0 1)

private instance : IsProbabilityMeasure law := by
  constructor
  rw [law, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc]
  norm_num

private theorem cdf_law (x : ℝ) : cdf law x = max (min x 1) 0 := by
  have hs : Iic x ∩ Icc 0 1 = Icc 0 (min x 1) := by
    ext y
    simp only [mem_inter_iff, mem_Iic, mem_Icc, le_min_iff]
    tauto
  rw [cdf_eq_real, law, measureReal_restrict_apply measurableSet_Iic, hs, Real.volume_real_Icc,
    sub_zero]

private theorem continuous_cdf_law : Continuous (cdf law) := by
  rw [show (cdf law : ℝ → ℝ) = fun x ↦ max (min x 1) 0 by funext x; exact cdf_law x]
  fun_prop

private theorem two_draw_acceptance_set : iidQuantileAcceptanceSet law 2 = Ioi (1 / 2 : ℝ) := by
  have hu : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hq : cdfQuantile law (1 / 2) = 1 / 2 := by
    have hc := cdf_cdfQuantile_eq_of_continuous law continuous_cdf_law hu
    refine le_antisymm ((cdfQuantile_le_iff law hu).mpr ?_) (le_of_not_gt fun hlt ↦ ?_)
    · rw [cdf_law]
      norm_num
    · rw [cdf_law] at hc
      have hh : max (min (cdfQuantile law (1 / 2)) 1) 0 < 1 / 2 :=
        max_lt (lt_of_le_of_lt (min_le_left _ _) hlt) (by norm_num)
      exact (ne_of_lt hh) hc
  rw [iidQuantileAcceptanceSet, ite_eq_right (by decide : (2 : ℕ) ≠ 1)]
  have hlevel : (1 : ℝ) - 1 / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
  rw [hlevel, hq]

-- The strict upper-tail rule rejects a tie, and here exactly half the mass is accepted.
example : law.real (iidQuantileAcceptanceSet law 2) = 1 / 2 ∧
    (1 / 2 : ℝ) ∉ iidQuantileAcceptanceSet law 2 := by
  refine ⟨?_, ?_⟩
  · simpa using measureReal_iidQuantileAcceptanceSet law continuous_cdf_law (n := 2) (by decide)
  · simp [two_draw_acceptance_set]

private theorem uniform_tail_moment : (∫ x in Ioi (1 / 2 : ℝ), x ∂law) = 3 / 8 := by
  have hs : Ioi (1 / 2 : ℝ) ∩ Icc 0 1 = Ioc (1 / 2) 1 := by
    ext y
    simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_Ioc]
    constructor
    · exact fun h ↦ ⟨h.1, h.2.2⟩
    · exact fun h ↦ ⟨h.1, (by norm_num : (0 : ℝ) ≤ 1 / 2).trans h.1.le, h.2⟩
  rw [law, Measure.restrict_restrict measurableSet_Ioi, hs,
    ← intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1), integral_id]
  norm_num

-- With two independent Uniform[0,1] draws the cutoff is 1/2, the finite factor is 3/4,
-- and the expected payoff is (1 + 1/2) · 3/8 = 9/16.
example :
    let P := Measure.pi (fun _ : Fin 2 ↦ law)
    let X : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i ω ↦ ω i
    (∫ ω, singleThresholdReward X (iidQuantileAcceptanceSet law 2) ω ∂P) = 9 / 16 ∧
      (3 / 4 : ℝ) * (∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X i ω) ∂P) ≤ 9 / 16 := by
  intro P X
  have hp (i : Fin 2) : MeasurePreserving (X i) P law := measurePreserving_eval _ i
  have hm (i : Fin 2) : Measurable (X i) := (hp i).measurable
  have hi (i : Fin 2) : Integrable (X i) P :=
    (hp i).integrable_comp_of_integrable (continuous_id.continuousOn.integrableOn_Icc (μ := volume))
  have hind : iIndepFun X P := iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have hpos : ∀ᵐ ω ∂P, ∀ i, 0 ≤ X i ω := by
    rw [ae_all_iff]
    intro i
    have hmem : ∀ᵐ x ∂law, x ∈ Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
    exact ((hp i).quasiMeasurePreserving.tendsto_ae.eventually hmem).mono fun _ hx ↦ hx.1
  have hre : law.real (Iic (1 / 2 : ℝ)) = 1 / 2 := by
    rw [← cdf_eq_real, cdf_law]
    norm_num
  have hreward : (∫ ω, singleThresholdReward X (iidQuantileAcceptanceSet law 2) ω ∂P) =
      (9 / 16 : ℝ) := by
    rw [two_draw_acceptance_set,
      integral_singleThresholdReward_eq_geom hm hi hind law (fun i ↦ (hp i).map_eq) hre,
      uniform_tail_moment, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
  refine ⟨hreward, ?_⟩
  have h := iid_threshold_prophet_inequality X hm hi hpos hind law (fun i ↦ (hp i).map_eq)
    continuous_cdf_law
  rw [hreward] at h
  norm_num at h ⊢
  exact h
