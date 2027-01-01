/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.SingleSwitchOptimalIntervention

/-! Tests of immediate and interior optimal switching for positive initial SIR fractions. -/

open Filter MeasureTheory Real Set
open scoped Topology

open MathlibExt.Biology.Epidemiology.SIR
open WantedExt.Biology.SingleSwitchOptimalInterventionWanted

private theorem remaining_window_pos : 0 < 1 - exp (-1 : ℝ) :=
  sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num))

/-- Below the threshold, immediate intervention attains the optimum. An admissible competitor
with the same control almost everywhere on `[0,1]` ties. Every other admissible competitor
is strictly worse. -/
example :
    AdmissibleControl 1 1 (singleSwitch 1 1 0) ∧
      ∃ x y, IsControlledSolution 1 1 (1 / 4) (1 / 4) (singleSwitch 1 1 0) x y ∧
        ∀ σ X Y, AdmissibleControl 1 1 σ →
          IsControlledSolution 1 1 (1 / 4) (1 / 4) σ X Y →
          (σ =ᵐ[volume.restrict (Icc 0 1)] singleSwitch 1 1 0 →
            finalSusceptibles 1 1 (X 1) (Y 1) = finalSusceptibles 1 1 (x 1) (y 1)) ∧
          (¬ σ =ᵐ[volume.restrict (Icc 0 1)] singleSwitch 1 1 0 →
            finalSusceptibles 1 1 (X 1) (Y 1) < finalSusceptibles 1 1 (x 1) (y 1)) := by
  obtain ⟨u, v, r, h, hu, hv, hr, -⟩ :=
    exists_isSolution_nonneg (β := (1 : ℝ) * 1) (γ := 1) (N := 1)
      (by norm_num) (S₀ := 1 / 4) (I₀ := 1 / 4) (R₀ := 1 - 1 / 4 - 1 / 4)
      (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨τ, -, ha, ⟨x, y, hs, hopt⟩, hzero, -⟩ :=
    exists_unique_singleSwitch_optimal 1 1 1 (1 / 4) (1 / 4)
      one_pos one_pos one_pos (by norm_num) (by norm_num) (by norm_num) u v r h hu hv hr
  have hlow : (1 / 4 : ℝ) ≤ 1 / (1 * (1 - exp (-1 * 1))) := by
    simp only [one_mul, mul_one]
    exact (le_div_iff₀ remaining_window_pos).mpr (by linarith [exp_pos (-1)])
  obtain rfl := hzero hlow
  refine ⟨ha, x, y, hs, fun σ X Y hσ hsol => ?_⟩
  obtain ⟨hle, heq⟩ := hopt σ X Y hσ hsol
  exact ⟨heq.mpr, fun hne => lt_of_le_of_ne hle (hne ∘ heq.mp)⟩

private theorem immediate_admissible : AdmissibleControl 4 1 (singleSwitch 4 1 0) := by
  refine ⟨Measurable.ite (measurableSet_Iio.union measurableSet_Ioi)
    measurable_const measurable_const, ?_, ?_⟩
  · intro t ht
    have hleft : ¬ t < 0 := not_lt.mpr ht.1
    have hright : ¬ 1 < t := not_lt.mpr ht.2
    simp [singleSwitch, hleft, hright]
  · intro t ht
    simp [singleSwitch, ht]

private theorem immediate_solution :
    IsControlledSolution 1 1 (3 / 4) (1 / 4) (singleSwitch 4 1 0)
      (fun _ => 3 / 4) (fun t => (1 / 4) * exp (-t)) := by
  have hzero : ∀ t ∈ Icc (0 : ℝ) 1, singleSwitch 4 1 0 t = 0 := fun t ht => by
    simp [singleSwitch, not_lt.mpr ht.1, not_lt.mpr ht.2]
  have hI : ∀ t ∈ Icc (0 : ℝ) 1, uIcc 0 t ⊆ Icc 0 1 := fun t ht => by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc le_rfl ht.2
  refine ⟨continuousOn_const, by fun_prop, ?_, ?_, ?_, ?_⟩
  · apply (intervalIntegrable_const (c := (0 : ℝ))).congr
    intro t ht
    simp [hzero t (hI 1 ⟨zero_le_one, le_rfl⟩ (uIoc_subset_uIcc ht))]
  · intro t ht
    have hexp : exp (-t) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr ht.1)
    refine ⟨by norm_num, by positivity, ?_⟩
    linarith
  · intro t ht
    rw [intervalIntegral.integral_congr (g := fun _ => 0) (fun s hs => by
      simp [hzero s (hI t ht hs)]), intervalIntegral.integral_zero, sub_zero]
  · intro t ht
    have hd : ∀ s ∈ uIcc 0 t, HasDerivAt (fun s => (1 / 4 : ℝ) * exp (-s))
        (-(1 / 4 * exp (-s))) s := fun s _ =>
      ((hasDerivAt_neg s).exp.const_mul (1 / 4)).congr_deriv (by ring)
    rw [intervalIntegral.integral_congr (g := fun s => -(1 / 4 * exp (-s))) (fun s hs => by
      simp [hzero s (hI t ht hs)]), intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (by apply Continuous.intervalIntegrable; fun_prop)]
    simp

/-- Above the threshold, the interior switch solves the unique threshold equation and strictly
improves the final size over an immediate switch. -/
example :
    ∃ u v r, IsSolution (1 * 4) 1 1 u v r ∧ u 0 = 3 / 4 ∧ v 0 = 1 / 4 ∧
      ∃ τ ∈ Ioo (0 : ℝ) 1,
        u τ = 1 / (4 * (1 - exp (-(1 - τ)))) ∧
        (∀ s ∈ Ioo (0 : ℝ) 1, u s = 1 / (4 * (1 - exp (-(1 - s)))) → s = τ) ∧
        ∃ x y, IsControlledSolution 1 1 (3 / 4) (1 / 4) (singleSwitch 4 1 τ) x y ∧
          finalSusceptibles 1 4 (3 / 4) (1 / 4 * exp (-1)) <
            finalSusceptibles 1 4 (x 1) (y 1) := by
  obtain ⟨u, v, r, h, hu, hv, hr, -⟩ :=
    exists_isSolution_nonneg (β := (1 : ℝ) * 4) (γ := 1) (N := 1)
      (by norm_num) (S₀ := 3 / 4) (I₀ := 1 / 4) (R₀ := 1 - 3 / 4 - 1 / 4)
      (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨τ, -, -, ⟨x, y, hs, hopt⟩, -, hinterior⟩ :=
    exists_unique_singleSwitch_optimal 1 4 1 (3 / 4) (1 / 4)
      one_pos (by norm_num) one_pos (by norm_num) (by norm_num) (by norm_num) u v r h hu hv hr
  have hexp : exp (-1 : ℝ) ≤ 1 / 2 := by
    rw [exp_neg, inv_eq_one_div, div_le_div_iff_of_pos_left one_pos (exp_pos _) (by norm_num)]
    linarith [add_one_le_exp 1]
  have hhigh : 1 / (4 * (1 - exp (-1 * 1))) < (3 / 4 : ℝ) := by
    simp only [mul_one]
    exact (div_lt_iff₀ (mul_pos (by norm_num) remaining_window_pos)).mpr (by linarith)
  obtain ⟨hτ, hroot, hunique⟩ := hinterior hhigh
  refine ⟨u, v, r, h, hu, hv, τ, hτ, ?_, ?_, x, y, hs, ?_⟩
  · simpa only [neg_mul, one_mul] using hroot
  · intro s hs' heq
    apply hunique s hs'
    simpa only [neg_mul, one_mul] using heq
  · obtain ⟨hle, heq⟩ := hopt _ _ _ immediate_admissible immediate_solution
    refine lt_of_le_of_ne hle fun hfinal => ?_
    have hctrl := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Icc_self.trans
      (Icc_subset_Icc le_rfl hτ.2.le)) (heq.mp hfinal)
    have hempty : ∀ᵐ t ∂volume.restrict (Ioo 0 τ), False := by
      filter_upwards [hctrl, ae_restrict_mem measurableSet_Ioo] with t ht ht'
      have hT : ¬ 1 < t := not_lt.mpr (ht'.2.le.trans hτ.2.le)
      have h0 : ¬ t < 0 := not_lt.mpr ht'.1.le
      simp [singleSwitch, hT, h0, ht'.2] at ht
    have hnull : volume (Ioo 0 τ) = 0 := by
      rw [ae_iff] at hempty
      simpa only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] using hempty
    exact (Measure.measure_Ioo_pos volume).mpr hτ.1 |>.ne' hnull
