/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.OptimalQuarantineDensityRatio
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tests for the quarantine density-ratio rule

Two feature strata can receive different durations at the same threshold. A separate
example tests why a later superlevel interval also needs a boundary comparison: with the
same unimodal incubation law in both strata, its right endpoint need not minimize mean duration.
-/

namespace Epidemiology.OptimalQuarantine.Tests

open MeasureTheory Set Filter
open scoped Topology

-- A common level gives different release times for different feature likelihood ratios.
example (b : Bool) : densityRatioDuration (fun _ : Bool => 1)
    (fun i y => (if i then 8 / 5 else 2 / 5) / (1 + y) ^ 2) (1 / 10) b =
    if b then 3 else 1 := by
  apply SupportedCrossing.duration_eq (p := fun _ : Bool => 1) (x := b) _ zero_lt_one
  apply SupportedCrossing.of_strictAntiOn
  · intro a ha d hd had
    change 0 < a at ha
    change 0 < d at hd
    have hnum : 0 < (if b then (8 / 5 : ℝ) else 2 / 5) := by cases b <;> norm_num
    exact div_lt_div_of_pos_left hnum (by positivity : 0 < (1 + a) ^ 2)
      (by nlinarith [mul_pos (sub_pos.mpr had) (show 0 < 2 + a + d by linarith)])
  · cases b <;> norm_num
  · cases b <;> norm_num

-- Conditional density and CDF on positive times. Outside that domain we only use
-- their rational formulas to differentiate at nonnegative endpoints.
private noncomputable def incubation (y : ℝ) : ℝ := 2 * y / (1 + y) ^ 3
private noncomputable def cumulative (y : ℝ) : ℝ := (y / (1 + y)) ^ 2

private theorem incubation_deriv {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt incubation ((2 - 4 * x) / (1 + x) ^ 4) x := by
  have hn : (1 + x) ^ 3 ≠ 0 := by positivity
  have hd := ((hasDerivAt_const x (2 : ℝ)).mul (hasDerivAt_id x)).div
    (((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).pow 3) hn
  refine hd.congr_deriv ?_
  change ((0 * x + 2 * 1) * (1 + x) ^ 3 - 2 * x * (3 * (1 + x) ^ 2 * (0 + 1))) /
    ((1 + x) ^ 3) ^ 2 = (2 - 4 * x) / (1 + x) ^ 4
  field_simp [show 1 + x ≠ 0 by positivity]
  ring

private theorem cumulative_deriv {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt cumulative (incubation x) x := by
  have hn : 1 + x ≠ 0 := by positivity
  have hd := ((hasDerivAt_id x).div ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x))
    hn).pow 2
  refine hd.congr_deriv ?_
  change 2 * (x / (1 + x)) ^ 1 * ((1 * (1 + x) - x * (0 + 1)) / (1 + x) ^ 2) =
    2 * x / (1 + x) ^ 3
  field_simp [hn]
  ring

private theorem prefix_eq {t : ℝ} (ht : 0 ≤ t) : detectionWeight incubation t = cumulative t := by
  have hsub : Icc 0 t ⊆ Ici (0 : ℝ) := fun _ hy => hy.1
  have hcont : ContinuousOn incubation (Icc 0 t) := fun x hx =>
    (incubation_deriv (hsub hx)).continuousAt.continuousWithinAt
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (fun x hx => (cumulative_deriv (hsub hx)).continuousAt.continuousWithinAt)
    (fun x hx => cumulative_deriv hx.1.le) (hcont.intervalIntegrable_of_Icc ht)
  simpa [detectionWeight, cumulative] using h

-- The primitive is normalized and the density is positive, continuous, and strictly unimodal.
example : Tendsto cumulative atTop (𝓝 1) := by
  have hinf : Tendsto (fun t : ℝ => 1 + t) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) tendsto_id
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp hinf)
  have hr : (fun t : ℝ => 1 - (1 + t)⁻¹) =ᶠ[atTop] fun t => t / (1 + t) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    field_simp [show 1 + t ≠ 0 by positivity]
    ring
  change Tendsto (fun t : ℝ => (t / (1 + t)) ^ 2) atTop (𝓝 1)
  simpa only [sub_zero, one_pow] using (h.congr' hr).pow 2

private theorem unimodal : (∀ y > 0, 0 < incubation y) ∧ ContinuousOn incubation (Ioi 0) ∧
    StrictMonoOn incubation (Icc 0 (1 / 2)) ∧ StrictAntiOn incubation (Ici (1 / 2)) := by
  refine ⟨fun y hy => by unfold incubation; positivity,
    fun x hx => (incubation_deriv hx.le).continuousAt.continuousWithinAt, ?_, ?_⟩
  · apply strictMonoOn_of_deriv_pos (convex_Icc ..)
      (fun x hx => (incubation_deriv hx.1).continuousAt.continuousWithinAt)
    intro x hx
    rw [interior_Icc] at hx
    rw [(incubation_deriv hx.1.le).deriv]
    exact div_pos (by linarith [hx.2]) (by have := hx.1; positivity)
  · apply strictAntiOn_of_deriv_neg (convex_Ici _)
      (fun x hx => (incubation_deriv (by linarith [show 1 / 2 ≤ x from hx])).continuousAt
        |>.continuousWithinAt)
    intro x hx
    rw [interior_Ici] at hx
    have h : (1 : ℝ) / 2 < x := hx
    rw [(incubation_deriv (by linarith : 0 ≤ x)).deriv]
    have hx₀ : 0 < x := by linarith
    exact div_neg_of_neg_of_pos (by linarith) (by positivity)

-- The same rising-then-falling density does pass the boundary test at a lower level.
private theorem supported_at_two : SupportedCrossing incubation (4 / 27) 2 := by
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h₂ : incubation 2 = 4 / 27 := by norm_num [incubation]
  have hcont : ContinuousOn incubation (Icc 0 (1 / 2)) := fun x hx =>
    (incubation_deriv hx.1).continuousAt.continuousWithinAt
  obtain ⟨a, ha, he⟩ := intermediate_value_Icc hhalf hcont
    (show (4 / 27 : ℝ) ∈ Icc (incubation 0) (incubation (1 / 2)) by norm_num [incubation])
  have hinc := unimodal.2.2.1
  have hdec := unimodal.2.2.2
  refine ⟨by norm_num, h₂, fun y hy => ?_, a, ⟨ha.1, by linarith [ha.2]⟩, ?_, ?_, ?_⟩
  · rw [← h₂]
    exact hdec (by norm_num : (2 : ℝ) ∈ Ici (1 / 2)) (by change 1 / 2 ≤ y; linarith) hy
  · intro y hy
    rw [← he]
    exact hinc ⟨hy.1.le, hy.2.le.trans ha.2⟩ ha hy.2
  · intro y hy
    by_cases h : y ≤ 1 / 2
    · rw [← he]
      exact hinc ha ⟨ha.1.trans hy.1.le, h⟩ hy.1
    · rw [← h₂]
      exact hdec (le_of_lt (lt_of_not_ge h)) (by norm_num : (2 : ℝ) ∈ Ici (1 / 2)) hy.2
  · intro _
    change 4 / 27 * 2 ≤ detectionWeight incubation 2
    rw [prefix_eq (by norm_num)]
    norm_num [cumulative]

-- With this law in every stratum, even a feature-dependent competitor with escape at
-- most 5/9 must cost at least two, with equality only for duration two almost surely.
example {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {t : X → ℝ} (ht : Admissible μ (fun _ => 1) (fun _ => incubation) t)
    (hfeas : escape μ (fun _ => incubation) t ≤ 5 / 9) :
    2 ≤ (∫ x, t x ∂μ) ∧ ((2 : ℝ) = (∫ x, t x ∂μ) ↔ (fun _ => (2 : ℝ)) =ᵐ[μ] t) := by
  have hs : Admissible μ (fun _ => 1) (fun _ => incubation) (fun _ => 2) := by
    refine ⟨ae_of_all _ (fun _ => by norm_num), ae_of_all _ (fun _ => ?_),
      integrable_const _, integrable_const _⟩
    have hcont : ContinuousOn incubation (Icc 0 2) := fun x hx =>
      (incubation_deriv hx.1).continuousAt.continuousWithinAt
    exact hcont.intervalIntegrable_of_Icc (by norm_num)
  have hesc : escape μ (fun _ => incubation) (fun _ => 2) = 5 / 9 := by
    simp [escape, prefix_eq (by norm_num : (0 : ℝ) ≤ 2), cumulative]
    norm_num
  have hcross : ∀ᵐ _x ∂μ, SupportedCrossing incubation (4 / 27 * 1) 2 :=
    ae_of_all _ (fun _ => by simpa using supported_at_two)
  simpa using optimal_of_supportedCrossing (by norm_num : (0 : ℝ) < 4 / 27) hs ht hcross
    (hfeas.trans_eq hesc.symm)

private noncomputable def joint (_ : Fin 2) (y : ℝ) : ℝ := (1 / 2) * incubation y

private theorem on_right_branch {s : ℝ} (hs : 1 / 2 ≤ s) (x : Fin 2) :
    densityRatioDuration (fun _ => 1 / 2) joint (incubation s) x = s := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨by linarith, ?_⟩, ?_⟩
  · change incubation s ≤ (1 / 2 * incubation s) / (1 / 2)
    linarith
  · intro y hy
    obtain ⟨_, hv⟩ := hy
    change incubation s ≤ (1 / 2 * incubation y) / (1 / 2) at hv
    by_contra! h
    have hlt := unimodal.2.2.2 hs (hs.trans h.le) h
    linarith

-- The counterexample is strictly inside the allowed range: the cutoff 75/256 is below
-- the peak 8/27, and its escape 55/64 is below the escape 8/9 at the peak.
example :
    let p : Fin 2 → ℝ := fun _ => 1 / 2
    let s := densityRatioDuration p joint (75 / 256)
    let t : Fin 2 → ℝ := fun i => if i = 0 then 3 / 37 else 21 / 19
    escape Measure.count joint t = escape Measure.count joint s ∧
      escape Measure.count joint s = 55 / 64 ∧
      escape Measure.count joint s <
        escape Measure.count joint (densityRatioDuration p joint (8 / 27)) ∧
      (∫ i, p i * t i ∂Measure.count) < ∫ i, p i * s i ∂Measure.count := by
  dsimp only
  have hcut : densityRatioDuration (fun _ => 1 / 2) joint (75 / 256) = fun _ => 3 / 5 := by
    funext i
    rw [show (75 / 256 : ℝ) = incubation (3 / 5) by norm_num [incubation]]
    exact on_right_branch (by norm_num) i
  have hpeak : densityRatioDuration (fun _ => 1 / 2) joint (8 / 27) = fun _ => 1 / 2 := by
    funext i
    rw [show (8 / 27 : ℝ) = incubation (1 / 2) by norm_num [incubation]]
    exact on_right_branch le_rfl i
  rw [hcut, hpeak]
  have hmass (i : Fin 2) {t : ℝ} (ht : 0 ≤ t) :
      detectionWeight (joint i) t = 1 / 2 * cumulative t := by
    simp only [detectionWeight, joint, intervalIntegral.integral_const_mul]
    rw [← prefix_eq ht, detectionWeight]
  simp [escape, integral_fintype, Fin.sum_univ_two]
  norm_num [hmass _ (by norm_num : (0 : ℝ) ≤ 3 / 37), hmass _ (by norm_num : (0 : ℝ) ≤ 21 / 19),
    hmass _ (by norm_num : (0 : ℝ) ≤ 3 / 5), hmass _ (by norm_num : (0 : ℝ) ≤ 1 / 2), cumulative]

end Epidemiology.OptimalQuarantine.Tests
