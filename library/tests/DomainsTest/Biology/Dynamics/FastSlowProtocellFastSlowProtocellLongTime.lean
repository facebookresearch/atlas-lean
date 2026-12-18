/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.FastSlowProtocellFastSlowProtocellLongTime

/-!
# Threshold cases for uniform initial compositions

Tests for extinction below and at the threshold, and for convergence to the uniform
steady law above the threshold when both Beta parameters are one and `η = 0`.
-/

namespace DomainsTest.Biology.Dynamics.FastSlowProtocellFastSlowProtocellLongTime

open Filter MeasureTheory Set WantedExt.Biology.FastSlowProtocellWanted
open scoped Topology

private noncomputable def uniformCompositions : Measure ℝ := volume.restrict (Icc 0 1)

private lemma uniformCompositions_holder : holderExponentNearOne uniformCompositions = 1 := by
  have htail : ∀ᶠ r : ℝ in 𝓝[>] 0, (uniformCompositions (Icc (1 - r) 1)).toReal = r := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with r hr
    have hsub : Icc (1 - r) 1 ⊆ Icc (0 : ℝ) 1 :=
      Icc_subset_Icc_left (sub_nonneg.mpr hr.2.le)
    rw [uniformCompositions, Measure.restrict_apply measurableSet_Icc, inter_eq_left.mpr hsub,
      Real.volume_Icc]
    rw [show (1 : ℝ) - (1 - r) = r by ring, ENNReal.toReal_ofReal hr.1.le]
  have hone : Tendsto (fun r : ℝ => (uniformCompositions (Icc (1 - r) 1)).toReal / r ^ (1 : ℝ))
      (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [htail, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with r hr hr₀
    rw [hr, Real.rpow_one, div_self (ne_of_gt hr₀)]
  have hset : {α : ℝ | 0 ≤ α ∧ ∃ L : ℝ, 0 < L ∧
      Tendsto (fun r : ℝ => (uniformCompositions (Icc (1 - r) 1)).toReal / r.rpow α)
        (𝓝[>] 0) (𝓝 L)} = {1} := by
    ext α
    constructor
    · rintro ⟨_, L, hL, hlim⟩
      simp only [mem_singleton_iff]
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h := (Real.continuousAt_rpow_const 0 (1 - α)
          (Or.inr (sub_pos.mpr hlt).le)).tendsto
        rw [Real.zero_rpow (sub_pos.mpr hlt).ne'] at h
        have hzero := (h.mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).congr' (f₂ := fun r : ℝ =>
            (uniformCompositions (Icc (1 - r) 1)).toReal / r ^ α) (by
              filter_upwards [htail, self_mem_nhdsWithin] with r hr hr₀
              rw [hr, Real.rpow_sub hr₀, Real.rpow_one])
        exact hL.ne' (tendsto_nhds_unique hlim hzero)
      · have h := (Real.continuousAt_rpow_const 0 (α - 1)
          (Or.inr (sub_pos.mpr hgt).le)).tendsto
        rw [Real.zero_rpow (sub_pos.mpr hgt).ne'] at h
        have hprod := hlim.mul (h.mono_left nhdsWithin_le_nhds)
        rw [mul_zero] at hprod
        have hzero := hprod.congr' (f₂ := fun _ : ℝ => (1 : ℝ)) (by
          filter_upwards [htail, self_mem_nhdsWithin] with r hr hr₀
          rw [hr]
          change r / r ^ α * r ^ (α - 1) = 1
          rw [Real.rpow_sub hr₀, Real.rpow_one]
          field_simp [(ne_of_gt hr₀), (Real.rpow_pos_of_pos hr₀ α).ne'])
        exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hzero)
    · intro h
      have he : α = 1 := mem_singleton_iff.mp h
      subst α
      exact ⟨zero_le_one, 1, zero_lt_one, hone⟩
  unfold holderExponentNearOne
  rw [hset, csInf_singleton]

example (μ : ℝ → Measure ℝ)
    (hsol : IsProtocellSolution 1 0 (1 / 2) uniformCompositions μ) :
    TendstoWeakly μ (Measure.dirac (0 : ℝ)) :=
  (fastSlow_protocell_longTime uniformCompositions μ (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) uniformCompositions_holder hsol).1 (by norm_num)

example (μ : ℝ → Measure ℝ)
    (hsol : IsProtocellSolution 1 0 1 uniformCompositions μ) :
    TendstoWeakly μ (Measure.dirac (0 : ℝ)) :=
  (fastSlow_protocell_longTime uniformCompositions μ (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) uniformCompositions_holder hsol).1 (by norm_num)

private lemma uniform_steadyState :
    protocellSteadyState 1 0 2 1 = volume.restrict (Ioo (0 : ℝ) 1) := by
  have hd (x : ℝ) : protocellSteadyDensity 1 0 2 1 x = 1 := by
    norm_num [protocellSteadyDensity]
  have hZ : protocellNormalizingConst 1 0 2 1 = 1 := by
    simp [protocellNormalizingConst, hd, Measure.real, Real.volume_Ioo]
  unfold protocellSteadyState
  simp only [hd, hZ, div_one, ENNReal.ofReal_one]
  rw [← withDensity_indicator_one (μ := volume) (s := Ioo (0 : ℝ) 1) measurableSet_Ioo]
  classical
  congr 1
  funext x
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · rw [Set.indicator_of_mem hx]
    simp [hx]
  · rw [Set.indicator_of_notMem hx]
    simp [hx]

example (μ : ℝ → Measure ℝ)
    (hsol : IsProtocellSolution 1 0 2 uniformCompositions μ) :
    TendstoWeakly μ (volume.restrict (Ioo (0 : ℝ) 1)) := by
  rw [← uniform_steadyState]
  exact (fastSlow_protocell_longTime uniformCompositions μ (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) uniformCompositions_holder hsol).2 (by norm_num)

end DomainsTest.Biology.Dynamics.FastSlowProtocellFastSlowProtocellLongTime
