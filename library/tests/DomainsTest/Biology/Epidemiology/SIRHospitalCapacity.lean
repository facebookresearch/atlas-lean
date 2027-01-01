/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.SIRExistence
import Domains.Biology.Epidemiology.SIRHospitalCapacity
import Domains.Biology.Epidemiology.SIRSingleSwitchIntervention

/-!
# Tests for the optimal SIR intervention under a hospital-capacity constraint

* An inactive constraint: with capacity `K = 1` the constrained optimal control is the
  unconstrained one.
* An active constraint: the infected fraction stays below capacity until the boundary arc, on
  which the susceptible fraction is affine, and the end of the arc falls under one of the three
  cases of the switching rule.
* An instance without strict measures, for which both optimizers are constructed.
-/

namespace DomainsTest.Biology.Epidemiology.SIRHospitalCapacity

open Set Filter MeasureTheory WantedExt.Biology.SIRHospitalCapacity
open Domains.Biology.Epidemiology.SIRSingleSwitchIntervention
open scoped Topology

/-- Three exhaustive cases for `w` relative to `0` and `k`, with the conclusion of each. -/
private theorem three_cases {w k : ℝ} {A B C : Prop} (h1 : w ≤ 0 → A) (h2 : 0 < w ∧ w ≤ k → B)
    (h3 : k < w → C) : A ∨ (0 < w ∧ w ≤ k ∧ B) ∨ C := by
  rcases le_or_gt w 0 with h | h
  · exact Or.inl (h1 h)
  · rcases le_or_gt w k with h' | h'
    · exact Or.inr (Or.inl ⟨h, h', h2 ⟨h, h'⟩⟩)
    · exact Or.inr (Or.inr (h3 h'))

/-! ### An inactive constraint -/

/-- An epidemic with capacity `K = 1`, which no trajectory exceeds. -/
private noncomputable def ample : Parameters where
  γ := 1
  σs := 1 / 2
  σf := 2
  T := 10
  τ := 2
  K := 1
  x₀ := 9 / 10
  y₀ := 1 / 10

-- The constrained optimal control is the unconstrained one: free, strict once, then free.
example (a₀ a : Intervention) (h₀ : Optimal ample false a₀)
    (hu : ∀ b : Intervention, Optimal ample false b → SameControl ample b a₀)
    (h : Optimal ample true a) :
    SameControl ample a a₀ ∧ ∃ t₁ μ : ℝ, 0 ≤ t₁ ∧ 0 ≤ μ ∧ t₁ + μ ≤ 10 ∧
      a.σ =ᵐ[volume.restrict (Icc 0 10)] fourPhaseControl ample a.x t₁ t₁ μ := by
  have hlt : ∀ {q : Bool} {b : Intervention}, Admissible ample q b →
      ∀ t ∈ Icc 0 ample.T, b.y t < ample.K := fun hb t ht => by
    obtain ⟨h1, -, h2⟩ := hb.2.2.2.1 t ht
    change _ < (1 : ℝ)
    linarith
  have hle : ∀ t ∈ Icc 0 ample.T, a₀.y t ≤ ample.K := fun t ht => (hlt h₀.1 t ht).le
  obtain ⟨-, t₁, t₂, μ, h1, -, h2, h3, h4, -, h5, -⟩ :=
    optimal_control_and_switching_times ample (by norm_num [ample]) (by norm_num [ample])
      (by norm_num [ample]) (by norm_num [ample]) (by norm_num [ample]) (by norm_num [ample])
      (by norm_num [ample]) (by norm_num [ample]) (by norm_num [ample]) (by norm_num [ample])
      (by norm_num [ample]) a₀ a h₀ hu h (hlt h.1 _ ⟨by norm_num [ample], le_rfl⟩)
      fun ⟨t, ht, h6⟩ => absurd (hle t ht) (not_le.2 h6)
  obtain ⟨rfl, h7⟩ := h5 hle
  exact ⟨h7, t₁, μ, h1, h2, h3, h4⟩

/-! ### An active constraint -/

/-- An epidemic with capacity `K = 1 / 5`, which the free trajectory exceeds. -/
private noncomputable def tight : Parameters where
  γ := 1
  σs := 1 / 2
  σf := 3
  T := 10
  τ := 5
  K := 1 / 5
  x₀ := 9 / 10
  y₀ := 1 / 10

section Tight

variable (a₀ a : Intervention) (h₀ : Optimal tight false a₀)
  (hu : ∀ b : Intervention, Optimal tight false b → SameControl tight b a₀)
  (h : Optimal tight true a) (hT : a.y 10 < 1 / 5)
  (hc : ∀ s : ℝ, ContactOrExit tight a.y s → 1 / 3 < a.x s)
  (hex : ∃ t ∈ Icc (0 : ℝ) 10, 1 / 5 < a₀.y t)

include h₀ hu h hT hc hex

-- The infected fraction first reaches capacity at `t₁`, then stays there until `t₂ > t₁` while
-- the susceptible fraction falls at the constant rate `γ K = 1 / 5`.
example : ∃ t₁ t₂ : ℝ, 0 ≤ t₁ ∧ t₁ < t₂ ∧ t₂ ≤ 10 ∧ (∀ t ∈ Ico 0 t₁, a.y t ≠ 1 / 5) ∧
    ∀ t ∈ Icc t₁ t₂, a.y t = 1 / 5 ∧ a.x t = a.x t₁ - (t - t₁) / 5 := by
  obtain ⟨-, t₁, t₂, μ, h1, -, h2, h3, -, -, -, h4⟩ :=
    optimal_control_and_switching_times tight (by norm_num [tight]) (by norm_num [tight])
      (by norm_num [tight]) (by norm_num [tight]) (by norm_num [tight]) (by norm_num [tight])
      (by norm_num [tight]) (by norm_num [tight]) (by norm_num [tight]) (by norm_num [tight])
      (by norm_num [tight]) a₀ a h₀ hu h hT fun _ => hc
  obtain ⟨h5, S, I, R, -, -, -, -, h6, -, h7, h8, -⟩ := h4 hex
  have hT' : tight.T = 10 := rfl
  refine ⟨t₁, t₂, h1, h5, by linarith, fun t ht h9 => ?_, fun t ht => ⟨(h8 t ht).1, ?_⟩⟩
  · rw [h7 ⟨ht.1, ht.2.le⟩] at h9
    exact absurd (h6.2 ⟨⟨ht.1, ht.2.le.trans h6.1.1.2⟩, h9⟩) (not_le.2 ht.2)
  · rw [(h8 t ht).2]
    norm_num [tight]
    ring

-- Each case of the switching rule: the arc ends at or before the crossing time `tc` with zero
-- switching function, exactly at `tc`, or after `tc` with switching function `1 / (γ K) = 5`.
example : ∃ (t₁ t₂ tc μ : ℝ) (X Y : ℝ → ℝ), t₁ < t₂ ∧ t₁ ≤ tc ∧
    ControlledTrajectory tight (fourPhaseControl tight X t₁ t₂ μ) X Y ∧
    EqOn X a.x (Icc 0 t₁) ∧ EqOn Y a.y (Icc 0 t₁) ∧
    ((t₂ ≤ tc ∧ ∫ r in t₂..(t₂ + μ), (3 * X r - 1) / Y r = 0) ∨
      (t₂ = tc ∧ 0 < ∫ r in t₂..(t₂ + μ), (3 * X r - 1) / Y r ∧
        ∫ r in t₂..(t₂ + μ), (3 * X r - 1) / Y r ≤ 5) ∨
      (tc < t₂ ∧ ∫ r in t₂..(t₂ + μ), (3 * X r - 1) / Y r = 5)) := by
  obtain ⟨-, t₁, t₂, μ, -, -, -, -, -, -, -, h4⟩ :=
    optimal_control_and_switching_times tight (by norm_num [tight]) (by norm_num [tight])
      (by norm_num [tight]) (by norm_num [tight]) (by norm_num [tight]) (by norm_num [tight])
      (by norm_num [tight]) (by norm_num [tight]) (by norm_num [tight]) (by norm_num [tight])
      (by norm_num [tight]) a₀ a h₀ hu h hT fun _ => hc
  obtain ⟨h5, S, I, R, -, -, -, -, -, -, -, -, tf, tc, -, -, -, h6, h7, -, X, Y, h8, h9, h10,
    h11⟩ := h4 hex
  obtain ⟨h12, -, h13, h14, -⟩ := h8 t₂ h7
  have h15 : 1 / (tight.γ * tight.K) = 5 := by norm_num [tight]
  rw [h15] at h10 h11
  refine ⟨t₁, t₂, tc, _, X t₂, Y t₂, h5, h6.1.1, h12, h13, h14, ?_⟩
  rcases three_cases h9 h10 h11 with ⟨h16, h17, -⟩ | ⟨h16, h17, h18⟩ | ⟨h16, h17, -⟩
  · exact Or.inl ⟨h16.2, h17⟩
  · subst h18
    exact Or.inr (Or.inl ⟨rfl, h16, h17⟩)
  · exact Or.inr (Or.inr ⟨h16.1, h17⟩)

end Tight

/-! ### No strict measures -/

/-- An epidemic without an allowance for strict measures and with capacity `K = 1`. -/
private noncomputable def unaided : Parameters where
  γ := 1
  σs := 1 / 2
  σf := 3
  T := 10
  τ := 0
  K := 1
  x₀ := 9 / 10
  y₀ := 1 / 10

/-- Without an allowance, the budget forces the free control. -/
private theorem control_free {q : Bool} {b : Intervention} (hb : Admissible unaided q b) :
    b.σ =ᵐ[volume.restrict (Icc 0 10)] fun _ => 3 := by
  obtain ⟨h1, h2, -, -, h3, -⟩ := hb
  change IntervalIntegrable b.σ volume 0 10 at h1
  change ∀ᵐ t ∂volume.restrict (Icc 0 10), (1 / 2 : ℝ) ≤ b.σ t ∧ b.σ t ≤ 3 at h2
  change (1 / 2 : ℝ) * 0 + 3 * (10 - 0) ≤ ∫ t in (0 : ℝ)..10, b.σ t at h3
  have h4 : IntervalIntegrable (fun t => 3 - b.σ t) volume 0 10 :=
    intervalIntegrable_const.sub h1
  have h5 : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Icc 0 10)] fun t => 3 - b.σ t := by
    filter_upwards [h2] with t ht using sub_nonneg.2 ht.2
  have h6 : ∫ t in (0 : ℝ)..10, (3 - b.σ t) = 0 := by
    refine le_antisymm ?_
      (intervalIntegral.integral_nonneg_of_ae_restrict (by norm_num) h5)
    rw [intervalIntegral.integral_sub intervalIntegrable_const h1,
      intervalIntegral.integral_const, smul_eq_mul]
    linarith
  rw [← Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := volume) (a := (0 : ℝ)) (b := 10))] at h5 ⊢
  have h7 := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae (by norm_num) h5 h4).1 h6
  filter_upwards [h7] with t ht
  have h8 : 3 - b.σ t = 0 := ht
  linarith

/-- Without an allowance, every admissible intervention has the final size of the free
epidemic. -/
private theorem final_free {q : Bool} {b : Intervention} (hb : Admissible unaided q b) :
    b.finalSusceptible = finalSusceptible 3 (9 / 10) (1 / 10) := by
  have h1 := (ae_restrict_iff' measurableSet_Icc).1 (control_free hb)
  obtain ⟨-, -, ⟨hx, hy, -, -, heq⟩, hpos, -, -, S, I, R, hs, hS, hI, hR, hlim⟩ := hb
  change ContinuousOn b.x (Icc 0 10) at hx
  change ContinuousOn b.y (Icc 0 10) at hy
  change ∀ t ∈ Icc (0 : ℝ) 10, b.x t = 9 / 10 + (∫ r in (0 : ℝ)..t, -1 * b.σ r * b.x r * b.y r) ∧
    b.y t = 1 / 10 + ∫ r in (0 : ℝ)..t, 1 * b.σ r * b.x r * b.y r - 1 * b.y r at heq
  change S 0 = b.x 10 at hS
  change I 0 = b.y 10 at hI
  change R 0 = 1 - b.x 10 - b.y 10 at hR
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 10 := ⟨le_rfl, by norm_num⟩
  have h10 : (10 : ℝ) ∈ Icc (0 : ℝ) 10 := ⟨by norm_num, le_rfl⟩
  obtain ⟨hx10, hy10, hxy⟩ := hpos 10 h10
  have hx0 : b.x 0 = 9 / 10 := by simpa using (heq 0 h0).1
  have hy0 : b.y 0 = 1 / 10 := by simpa using (heq 0 h0).2
  have h2 : ∀ t ∈ Icc (0 : ℝ) 10, ∀ᵐ r, r ∈ uIoc 0 t → b.σ r = 3 := fun t ht => by
    filter_upwards [h1] with r hr hrt
    rw [uIoc_of_le ht.1] at hrt
    exact hr ⟨hrt.1.le, hrt.2.trans ht.2⟩
  have hc : IsControlledSolution 1 10 (fun _ => 3) b.x b.y := by
    refine ⟨hx, hy, fun t ht => ?_, fun t ht => ?_⟩
    · rw [hx0, (heq t ht).1, sub_eq_add_neg, ← intervalIntegral.integral_neg]
      congr 1
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [h2 t ht] with r hr hrt
      rw [hr hrt]
      ring
    · rw [hy0, (heq t ht).2]
      congr 1
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [h2 t ht] with r hr hrt
      rw [hr hrt]
  have h3 := hc.firstIntegral_eq_mul_exp (σ₀ := 3)
    ⟨measurable_const, Eventually.of_forall fun _ _ => ⟨by norm_num, le_rfl⟩⟩ (by norm_num) h10
  rw [hx0, hy0] at h3
  simp only [sub_self, mul_zero, intervalIntegral.integral_zero, Real.exp_zero, mul_one] at h3
  have h4 := tendsto_finalSusceptible_of_isSolution (γ := 1) (σ₀ := 3) hs one_pos (by norm_num)
    (hS ▸ hx10) (hI ▸ hy10) (by rw [hR]; linarith)
  rw [hS, hI] at h4
  rw [tendsto_nhds_unique hlim h4]
  have h5 := fun {x y x' y' : ℝ} => finalSusceptible_le_finalSusceptible_iff (σ₀ := 3)
    (x := x) (y := y) (x' := x') (y' := y') (by norm_num)
  exact le_antisymm ((h5 hx10 hy10 (by norm_num) (by norm_num)).2 h3.le)
    ((h5 (by norm_num) (by norm_num) hx10 hy10).2 h3.ge)

/-- The free epidemic is an admissible intervention. -/
private theorem exists_free : ∃ a : Intervention, ∀ q : Bool, Admissible unaided q a := by
  obtain ⟨S, I, R, hs, hS, hI, hR, hnn, htot, hpos⟩ :=
    MathlibExt.Biology.Epidemiology.SIR.exists_isSolution_nonneg (β := 1 * 3) (γ := 1) (N := 1)
      zero_le_one (by norm_num : (0 : ℝ) ≤ 9 / 10) (by norm_num : (0 : ℝ) ≤ 1 / 10) le_rfl
  have hSI : ∀ t, 0 ≤ t → 0 < S t ∧ 0 < I t ∧ S t + I t ≤ 1 := fun t ht =>
    ⟨(hpos t ht).1.2 (by norm_num), (hpos t ht).2.2 (by norm_num), by
      linarith [htot t ht, (hnn t ht).2.2]⟩
  obtain ⟨h1, h2, h3⟩ := hSI 10 (by norm_num)
  obtain ⟨S', I', R', hs', hS', hI', hR', -⟩ :=
    MathlibExt.Biology.Epidemiology.SIR.exists_isSolution_nonneg (β := 1 * 3) (γ := 1) (N := 1)
      zero_le_one h1.le h2.le (by linarith : (0 : ℝ) ≤ 1 - S 10 - I 10)
  have hlim := tendsto_finalSusceptible_of_isSolution (γ := 1) (σ₀ := 3) hs' one_pos
    (by norm_num) (hS' ▸ h1) (hI' ▸ h2) (by rw [hR']; linarith)
  have hSc : ContinuousOn S (Icc 0 10) := fun t ht =>
    (hs.hasDerivAt_susceptible t ht.1).continuousAt.continuousWithinAt
  have hIc : ContinuousOn I (Icc 0 10) := fun t ht =>
    (hs.hasDerivAt_infected t ht.1).continuousAt.continuousWithinAt
  have hi : ∀ t ∈ Icc (0 : ℝ) 10,
      IntervalIntegrable (fun r => -1 * 3 * S r * I r) volume 0 t ∧
        IntervalIntegrable (fun r => 1 * 3 * S r * I r - 1 * I r) volume 0 t := fun t ht => by
    have hsub : uIcc 0 t ⊆ Icc 0 10 := by
      rw [uIcc_of_le ht.1]
      exact Icc_subset_Icc le_rfl ht.2
    have hS1 := hSc.mono hsub
    have hI1 := hIc.mono hsub
    exact ⟨((continuousOn_const.mul hS1).mul hI1).intervalIntegrable,
      (((continuousOn_const.mul hS1).mul hI1).sub
        (continuousOn_const.mul hI1)).intervalIntegrable⟩
  have h10 : (10 : ℝ) ∈ Icc (0 : ℝ) 10 := ⟨by norm_num, le_rfl⟩
  have hcap : ∀ t, 0 ≤ t → I t ≤ 1 := fun t ht => by linarith [hSI t ht]
  refine ⟨⟨fun _ => 3, S, I, finalSusceptible 3 (S' 0) (I' 0)⟩, fun q =>
    ⟨intervalIntegrable_const, Eventually.of_forall fun _ => by norm_num [unaided],
      ⟨hSc, hIc, (hi 10 h10).1, (hi 10 h10).2, fun t ht => ⟨?_, ?_⟩⟩, fun t ht => hSI t ht.1,
      by norm_num [unaided], fun _ t ht => hcap t ht.1, S', I', R', hs', hS', hI', hR', hlim⟩⟩
  · have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t) (f := S)
      (fun r hr => ((hs.hasDerivAt_susceptible r (by
        rw [uIcc_of_le ht.1] at hr
        exact hr.1)).congr_deriv (by ring : _ = -1 * 3 * S r * I r))) (hi t ht).1
    change S t = 9 / 10 + ∫ r in (0 : ℝ)..t, -1 * 3 * S r * I r
    rw [this, hS]
    ring
  · have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t) (f := I)
      (fun r hr => ((hs.hasDerivAt_infected r (by
        rw [uIcc_of_le ht.1] at hr
        exact hr.1)).congr_deriv (by ring : _ = 1 * 3 * S r * I r - 1 * I r))) (hi t ht).2
    change I t = 1 / 10 + ∫ r in (0 : ℝ)..t, 1 * 3 * S r * I r - 1 * I r
    rw [this, hI]
    ring

-- Every hypothesis holds for the free epidemic, so it is the unique optimum for both problems.
example : ∃ a : Intervention, Optimal unaided true a ∧ Optimal unaided false a ∧
    a.σ =ᵐ[volume.restrict (Icc 0 10)] (fun _ => 3) ∧
    ∀ b : Intervention, Optimal unaided true b → SameControl unaided b a := by
  obtain ⟨a, ha⟩ := exists_free
  have hopt : ∀ q : Bool, Optimal unaided q a := fun q =>
    ⟨ha q, fun b hb => by rw [final_free hb, final_free (ha q)]⟩
  have hlt : ∀ t ∈ Icc 0 unaided.T, a.y t < unaided.K := fun t ht => by
    obtain ⟨h1, -, h2⟩ := (ha true).2.2.2.1 t ht
    change _ < (1 : ℝ)
    linarith
  refine ⟨a, hopt true, hopt false, control_free (ha true), ?_⟩
  exact (optimal_control_and_switching_times unaided (by norm_num [unaided])
    (by norm_num [unaided]) (by norm_num [unaided]) (by norm_num [unaided])
    (by norm_num [unaided]) (by norm_num [unaided]) (by norm_num [unaided])
    (by norm_num [unaided]) (by norm_num [unaided]) (by norm_num [unaided])
    (by norm_num [unaided]) a a (hopt false)
    (fun b hb => (control_free hb.1).trans (control_free (ha true)).symm) (hopt true)
    (hlt _ ⟨by norm_num [unaided], le_rfl⟩)
    fun ⟨t, ht, h1⟩ => absurd (hlt t ht) (not_lt.2 h1.le)).1

end DomainsTest.Biology.Epidemiology.SIRHospitalCapacity
