/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.SFSDivergence
public import Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectra
public import Domains.Biology.PopulationGenetics.Coalescent.SFSGrowth
public import Domains.Biology.PopulationGenetics.Coalescent.Tajima
public import Domains.Biology.PopulationGenetics.MultispeciesCoalescent
public import MathlibExt.InformationTheory.FiniteEntropy
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Algebra.Polynomial.Coeff

/-!
# Divergence of one-site frequency laws for neutral size histories

Proves all six theorems from `SFSDivergenceWanted` following Terhorst and Song, *Fundamental
limits on the accuracy of demographic inference based on the sample frequency spectrum*,
PNAS 112 (2015), 7677–7682, doi:10.1073/pnas.1503717112 (arXiv:1505.04228v1, §§2–3, §5).
-/

@[expose] public section

open MeasureTheory Finset InformationTheory Filter Topology
open MathlibExt.Biology.PopulationGenetics.Coalescent
open VariableSFS KingmanBlockCounting
open Domains.Biology.PopulationGenetics.Coalescent.SFSClassLength
open Domains.Biology.PopulationGenetics.Coalescent.SFSDivergence
open Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectra
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent (tavareProb_nonneg)

namespace WantedExt.Biology.PopulationGenetics.Coalescent.SFSDivergenceWanted

/-! ### Admissible clock properties and pushforward measure -/

private lemma cumRate_sub_eq {η : ℝ → ℝ} (hη : Admissible η) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    cumRate η t - cumRate η s = ∫ r in s..t, (η r)⁻¹ := by
  unfold cumRate
  have hst := (hη.localRate s hs).symm.trans (hη.localRate t ht)
  linarith [intervalIntegral.integral_add_adjacent_intervals (hη.localRate s hs) hst]

private lemma cumRate_continuousOn {η : ℝ → ℝ} (hη : Admissible η) :
    ContinuousOn (cumRate η) (Set.Ici 0) := by
  intro x hx
  have hT : 0 ≤ x + 1 := by linarith [Set.mem_Ici.mp hx]
  have hint : IntegrableOn (fun s => (η s)⁻¹) (Set.uIcc 0 (x + 1)) volume := by
    rw [Set.uIcc_of_le hT, integrableOn_Icc_iff_integrableOn_Ioc]
    exact (hη.localRate (x + 1) hT).1
  have hcont := intervalIntegral.continuousOn_primitive_interval hint
  rw [Set.uIcc_of_le hT] at hcont
  have hx' : x ∈ Set.Icc 0 (x + 1) := ⟨hx, by linarith⟩
  have hnhds : Set.Icc 0 (x + 1) ∈ 𝓝[Set.Ici 0] x := by
    rw [mem_nhdsWithin]
    refine ⟨Set.Iio (x + 1), isOpen_Iio, by simp, ?_⟩
    intro y ⟨hy1, hy2⟩
    exact ⟨hy2, le_of_lt hy1⟩
  exact (hcont x hx').mono_left (nhdsWithin_le_iff.mpr hnhds)

private lemma cumRate_strictMonoOn {η : ℝ → ℝ} (hη : Admissible η) :
    StrictMonoOn (cumRate η) (Set.Ici 0) := by
  intro s hs t ht hst
  have hdiff : cumRate η t - cumRate η s = ∫ r in Set.Ioc s t, (η r)⁻¹ := by
    rw [cumRate_sub_eq hη hs ht, intervalIntegral.integral_of_le hst.le]
  have hint : IntegrableOn (fun r => (η r)⁻¹) (Set.Ioc s t) :=
    ((hη.localRate s hs).symm.trans (hη.localRate t ht)).1
  have hpos : 0 < ∫ r in Set.Ioc s t, (η r)⁻¹ := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae _ hint]
    · have hsub : Set.Ioc s t ⊆ Function.support (fun r => (η r)⁻¹) ∩ Set.Ioc s t := by
        intro r hr
        exact ⟨inv_ne_zero (hη.pos r (le_trans hs hr.1.le)).ne', hr⟩
      calc (0 : ENNReal) < volume (Set.Ioc s t) := by simp [Real.volume_Ioc, hst]
        _ ≤ volume (Function.support (fun r => (η r)⁻¹) ∩ Set.Ioc s t) := measure_mono hsub
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact inv_nonneg.mpr (hη.pos r (le_trans hs hr.1.le)).le
  linarith

private lemma cumRate_nonneg {η : ℝ → ℝ} (hη : Admissible η) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ cumRate η t := by
  have h0 : cumRate η 0 = 0 := by simp [cumRate]
  simpa only [h0] using (cumRate_strictMonoOn hη).monotoneOn (le_refl 0) ht ht

private lemma cumRate_tendsto_atTop {η : ℝ → ℝ} (hη : Admissible η) :
    Tendsto (cumRate η) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro M
  by_contra hnot
  push Not at hnot
  have hle : ∀ t ≥ 0, cumRate η t ≤ M := by
    intro t ht
    obtain ⟨s, hs, hMs⟩ := hnot t
    exact le_trans ((cumRate_strictMonoOn hη).monotoneOn ht (le_trans ht hs) hs) hMs.le
  have hge : ∀ t ∈ Set.Ioi (0 : ℝ), Real.exp (-M) ≤ Real.exp (-cumRate η t) :=
    fun t ht => Real.exp_le_exp.mpr (neg_le_neg (hle t ht.le))
  have hinf : ¬ IntegrableOn (fun _ : ℝ => Real.exp (-M)) (Set.Ioi 0) := by
    rw [integrableOn_const_iff]
    push Not
    exact ⟨by simp [(Real.exp_pos (-M)).ne'], by simp [Real.volume_Ioi]⟩
  exact hinf (hη.pairSurvival.mono' aestronglyMeasurable_const
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact hge t ht))

private lemma aestronglyMeasurable_inv {η : ℝ → ℝ} (hη : Admissible η) :
    AEStronglyMeasurable (fun t => (η t)⁻¹) (volume.restrict (Set.Ioi 0)) := by
  have hunion : Set.Ioi (0 : ℝ) = ⋃ n : ℕ, Set.Ioc (0 : ℝ) (n + 1 : ℝ) := by
    ext x
    simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_gt x
      exact ⟨n, hx, by linarith⟩
    · rintro ⟨_, hx, _⟩; exact hx
  rw [hunion]
  refine aestronglyMeasurable_iUnion_iff.mpr fun n => ?_
  have hn : (0 : ℝ) ≤ n + 1 := by positivity
  exact (hη.localRate (n + 1) hn).1.aestronglyMeasurable

private lemma aemeasurable_ofReal_inv {η : ℝ → ℝ} (hη : Admissible η) :
    AEMeasurable (fun t => ENNReal.ofReal (η t)⁻¹) (volume.restrict (Set.Ioi 0)) :=
  ENNReal.measurable_ofReal.comp_aemeasurable (aestronglyMeasurable_inv hη).aemeasurable

private lemma cumRate_max_continuous {η : ℝ → ℝ} (hη : Admissible η) :
    Continuous (fun t => cumRate η (max t 0)) := by
  exact (cumRate_continuousOn hη).comp_continuous (continuous_id.max continuous_const)
    (fun t => le_max_right t 0)

private lemma exists_cumRate_eq {η : ℝ → ℝ} (hη : Admissible η) {y : ℝ} (hy : 0 ≤ y) :
    ∃ t ≥ 0, cumRate η t = y := by
  have h0 : cumRate η 0 = 0 := by simp [cumRate]
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((cumRate_tendsto_atTop hη).eventually_ge_atTop y)
  have hT0 : 0 ≤ max T 0 := le_max_right T 0
  have hcont : ContinuousOn (cumRate η) (Set.Icc 0 (max T 0)) :=
    (cumRate_continuousOn hη).mono (fun _ hx => hx.1)
  have hmem : y ∈ Set.Icc (cumRate η 0) (cumRate η (max T 0)) :=
    ⟨by rwa [h0], hT (max T 0) (le_max_left T 0)⟩
  obtain ⟨t, ht, hteq⟩ := intermediate_value_Icc hT0 hcont hmem
  exact ⟨t, ht.1, hteq⟩

private lemma lintegral_inv_mul_comp_cumRate {η : ℝ → ℝ} (hη : Admissible η)
    {φ : ℝ → ENNReal} (hφ : Measurable φ) :
    ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (η t)⁻¹ * φ (cumRate η t) = ∫⁻ u in Set.Ioi 0, φ u := by
  let R : ℝ → ℝ := fun t => cumRate η (max t 0)
  have hR_meas : Measurable R := (cumRate_max_continuous hη).measurable
  let μ : Measure ℝ := (volume.restrict (Set.Ioi 0)).withDensity (fun t => ENNReal.ofReal (η t)⁻¹)
  have hIoc : ∀ a b : ℝ, a < b →
      (μ.map R) (Set.Ioc a b) = (volume.restrict (Set.Ioi 0)) (Set.Ioc a b) := by
    intro a b hab
    rw [Measure.map_apply hR_meas measurableSet_Ioc]
    by_cases hb : b ≤ 0
    · have hempty : R ⁻¹' Set.Ioc a b ∩ Set.Ioi 0 = ∅ := by
        ext t
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc, Set.mem_Ioi,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro hR ht
        have hpos : 0 < R t := by
          simp only [R, max_eq_left ht.le]
          have h0 : cumRate η 0 = 0 := by simp [cumRate]
          rw [← h0]
          exact cumRate_strictMonoOn hη (le_refl 0) ht.le ht
        linarith [hR.2]
      have hLHS : μ (R ⁻¹' Set.Ioc a b) = 0 := by
        simp only [μ, withDensity_apply _ (hR_meas measurableSet_Ioc)]
        rw [Measure.restrict_restrict (hR_meas measurableSet_Ioc), hempty]
        simp
      have hRHS : (volume.restrict (Set.Ioi 0)) (Set.Ioc a b) = 0 := by
        rw [Measure.restrict_apply measurableSet_Ioc]
        have : Set.Ioc a b ∩ Set.Ioi 0 = ∅ := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi,
            Set.mem_empty_iff_false, iff_false]
          rintro ⟨⟨_, h2⟩, h3⟩; linarith
        rw [this, measure_empty]
      rw [hLHS, hRHS]
    · push Not at hb
      let a' : ℝ := max a 0
      have ha' : 0 ≤ a' := le_max_right a 0
      obtain ⟨s, hs0, hs⟩ := exists_cumRate_eq hη ha'
      obtain ⟨t, ht0, ht⟩ := exists_cumRate_eq hη hb.le
      have hst : s ≤ t := by
        by_contra hlt
        push Not at hlt
        have := cumRate_strictMonoOn hη ht0 hs0 hlt
        linarith [max_le hab.le hb.le]
      have hpre : R ⁻¹' Set.Ioc a b ∩ Set.Ioi 0 = Set.Ioc s t := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc, Set.mem_Ioi]
        constructor
        · rintro ⟨⟨h1, h2⟩, hx⟩
          have hRx : R x = cumRate η x := by simp [R, max_eq_left hx.le]
          rw [hRx] at h1 h2
          have ha'x : a' < cumRate η x := by
            refine max_lt h1 ?_
            have h0 : cumRate η 0 = 0 := by simp [cumRate]
            rw [← h0]
            exact cumRate_strictMonoOn hη (le_refl 0) hx.le hx
          constructor
          · by_contra hle; push Not at hle
            have := (cumRate_strictMonoOn hη).monotoneOn hx.le hs0 hle
            linarith
          · by_contra hlt; push Not at hlt
            have := cumRate_strictMonoOn hη ht0 hx.le hlt
            linarith
        · rintro ⟨hxs, hxt⟩
          have hx0 : 0 < x := lt_of_le_of_lt hs0 hxs
          have hRx : R x = cumRate η x := by simp [R, max_eq_left hx0.le]
          rw [hRx]
          refine ⟨⟨?_, ?_⟩, hx0⟩
          · have := cumRate_strictMonoOn hη hs0 hx0.le hxs
            linarith [le_max_left a 0]
          · have := (cumRate_strictMonoOn hη).monotoneOn hx0.le ht0 hxt
            linarith
      have hLHS : μ (R ⁻¹' Set.Ioc a b) = ENNReal.ofReal (b - a') := by
        simp only [μ, withDensity_apply _ (hR_meas measurableSet_Ioc)]
        rw [Measure.restrict_restrict (hR_meas measurableSet_Ioc), hpre]
        have hint : IntegrableOn (fun r => (η r)⁻¹) (Set.Ioc s t) :=
          ((hη.localRate s hs0).symm.trans (hη.localRate t ht0)).1
        rw [← ofReal_integral_eq_lintegral_ofReal hint
          (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
              exact inv_nonneg.mpr (hη.pos r (le_trans hs0 hr.1.le)).le)]
        rw [← intervalIntegral.integral_of_le hst, ← cumRate_sub_eq hη hs0 ht0, hs, ht]
      have hRHS : (volume.restrict (Set.Ioi 0)) (Set.Ioc a b) = ENNReal.ofReal (b - a') := by
        rw [Measure.restrict_apply measurableSet_Ioc]
        have hinter : Set.Ioc a b ∩ Set.Ioi 0 = Set.Ioc a' b := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi, a', max_lt_iff]
          tauto
        rw [hinter, Real.volume_Ioc]
      rw [hLHS, hRHS]
  have hloc : IsLocallyFiniteMeasure (μ.map R) := by
    refine ⟨fun x => ⟨Set.Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩⟩
    calc (μ.map R) (Set.Ioo (x - 1) (x + 1))
        ≤ (μ.map R) (Set.Ioc (x - 1) (x + 1)) := measure_mono Set.Ioo_subset_Ioc_self
      _ = (volume.restrict (Set.Ioi 0)) (Set.Ioc (x - 1) (x + 1)) :=
          hIoc (x - 1) (x + 1) (by linarith)
      _ ≤ volume (Set.Ioc (x - 1) (x + 1)) := Measure.restrict_apply_le _ _
      _ < ⊤ := by simp [Real.volume_Ioc]
  have hmap : μ.map R = volume.restrict (Set.Ioi 0) :=
    Measure.ext_of_Ioc (μ.map R) (volume.restrict (Set.Ioi 0)) hIoc
  have h1 : ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (η t)⁻¹ * φ (cumRate η t) =
      ∫⁻ t in Set.Ioi 0, ((fun t => ENNReal.ofReal (η t)⁻¹) * (φ ∘ R)) t := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp [R, max_eq_left (le_of_lt ht)]
  rw [h1, ← lintegral_withDensity_eq_lintegral_mul₀ (aemeasurable_ofReal_inv hη)
    (hφ.comp hR_meas).aemeasurable]
  change ∫⁻ a, φ (R a) ∂μ = _
  rw [← lintegral_map hφ hR_meas, hmap]

private lemma integrableOn_exp_cumRate {η : ℝ → ℝ} (hη : Admissible η) {m : ℕ} (hm : 2 ≤ m) :
    IntegrableOn (fun t => Real.exp (-(m.choose 2 : ℝ) * cumRate η t)) (Set.Ioi 0) := by
  have ha : (1 : ℝ) ≤ (m.choose 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos hm
  have hmeas : AEStronglyMeasurable (fun t => Real.exp (-(m.choose 2 : ℝ) * cumRate η t))
      (volume.restrict (Set.Ioi 0)) := by
    have hcont : Continuous (fun t => Real.exp (-(m.choose 2 : ℝ) * cumRate η (max t 0))) :=
      Real.continuous_exp.comp (continuous_const.mul (cumRate_max_continuous hη))
    refine hcont.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp [max_eq_left (le_of_lt ht)]
  refine hη.pairSurvival.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  apply Real.exp_le_exp.mpr
  have hR := cumRate_nonneg hη (le_of_lt ht)
  nlinarith

/-! ### Theorem 1: first-coalescence mean as density expectation -/

/-- Equation (1): for an admissible `η` and `m ≥ 2`,
`firstCoalMean η m = ∫_{t>0} t (a_m / η(t)) exp(−a_m Rη(t)) dt`, with `a_m = C(m,2)` and
`Rη = cumRate η`: the survival integral is the mean of the time-changed first-coalescence
density, in physical time. -/
theorem firstCoalMean_eq_density {η : ℝ → ℝ} (hη : Admissible η) {m : ℕ} (hm : 2 ≤ m) :
    firstCoalMean η m = ∫ t in Set.Ioi 0, t * ((m.choose 2 : ℝ) / η t) *
      Real.exp (-(m.choose 2 : ℝ) * cumRate η t) := by
  let a : ℝ := (m.choose 2 : ℝ)
  have ha : 0 < a := Nat.cast_pos.mpr (Nat.choose_pos hm)
  let g : ℝ → ℝ := fun t => (a / η t) * Real.exp (-a * cumRate η t)
  have htail (s : ℝ) (hs : 0 < s) :
      ∫⁻ t in Set.Ioi s, ENNReal.ofReal (g t) = ENNReal.ofReal (Real.exp (-a * cumRate η s)) := by
    let φ : ℝ → ENNReal := Set.indicator (Set.Ioi (cumRate η s))
      (fun u => ENNReal.ofReal (a * Real.exp (-a * u)))
    have hφ : Measurable φ :=
      (ENNReal.measurable_ofReal.comp (measurable_const.mul
        (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)))).indicator
        (measurableSet_Ioi : MeasurableSet (Set.Ioi (cumRate η s)))
    have hLHS : ∫⁻ t in Set.Ioi s, ENNReal.ofReal (g t) =
        ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (η t)⁻¹ * φ (cumRate η t) := by
      have hsub : Set.Ioi s ⊆ Set.Ioi (0 : ℝ) := fun t ht => lt_trans hs ht
      rw [← Set.inter_eq_self_of_subset_left hsub, ← Measure.restrict_restrict measurableSet_Ioi,
        ← lintegral_indicator measurableSet_Ioi]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have hiff : s < t ↔ cumRate η s < cumRate η t := by
        constructor
        · intro hst; exact cumRate_strictMonoOn hη hs.le ht.le hst
        · intro hR
          by_contra hle; push Not at hle
          have := (cumRate_strictMonoOn hη).monotoneOn ht.le hs.le hle
          linarith
      by_cases hst : s < t
      · have hR : cumRate η s < cumRate η t := hiff.mp hst
        simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr hst), φ,
          Set.indicator_of_mem (Set.mem_Ioi.mpr hR), g]
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (hη.pos t ht.le).le)]
        congr 1; ring
      · have hR : ¬ cumRate η s < cumRate η t := mt hiff.mpr hst
        simp [Set.indicator_of_notMem (show t ∉ Set.Ioi s from hst), φ,
          Set.indicator_of_notMem (show cumRate η t ∉ Set.Ioi (cumRate η s) from hR)]
    rw [hLHS, lintegral_inv_mul_comp_cumRate hη hφ]
    have hsub : Set.Ioi (cumRate η s) ⊆ Set.Ioi (0 : ℝ) := by
      intro u hu
      exact lt_of_le_of_lt (cumRate_nonneg hη hs.le) hu
    simp only [φ]
    rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      Set.inter_eq_self_of_subset_left hsub]
    have hint_exp : IntegrableOn (fun u => a * Real.exp (-a * u))
        (Set.Ioi (cumRate η s)) := by
      exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) (cumRate η s)).const_mul a
    rw [← ofReal_integral_eq_lintegral_ofReal hint_exp
      (ae_of_all _ fun u => mul_nonneg ha.le (Real.exp_pos _).le)]
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr ha) (cumRate η s)]
    congr 1
    field_simp [ha.ne']
  have hmeas_g : AEMeasurable (fun t => ENNReal.ofReal (g t)) (volume.restrict (Set.Ioi 0)) := by
    have h1 : AEMeasurable (fun t => ENNReal.ofReal (η t)⁻¹) (volume.restrict (Set.Ioi 0)) :=
      aemeasurable_ofReal_inv hη
    have h2 : Measurable (fun t => ENNReal.ofReal (a * Real.exp (-a * cumRate η (max t 0)))) :=
      ENNReal.measurable_ofReal.comp (measurable_const.mul
        (Real.continuous_exp.measurable.comp (measurable_const.mul
          (cumRate_max_continuous hη).measurable)))
    refine (h1.mul h2.aemeasurable).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change ENNReal.ofReal (η t)⁻¹ * ENNReal.ofReal (a * Real.exp (-a * cumRate η (max t 0))) =
      ENNReal.ofReal (g t)
    rw [max_eq_left ht.le, ← ENNReal.ofReal_mul (inv_nonneg.mpr (hη.pos t ht.le).le)]
    congr 1; simp [g]; ring
  have htonelli :
      ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (t * g t) =
        ∫⁻ s in Set.Ioi 0, ENNReal.ofReal (Real.exp (-a * cumRate η s)) := by
    let F : ℝ → ℝ → ENNReal := fun s t =>
      Set.indicator {q : ℝ × ℝ | q.1 < q.2} (fun q => ENNReal.ofReal (g q.2)) (s, t)
    have hF_meas : AEMeasurable (Function.uncurry F)
        ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioi 0))) := by
      have hset : MeasurableSet {q : ℝ × ℝ | q.1 < q.2} :=
        (isOpen_lt continuous_fst continuous_snd).measurableSet
      exact hmeas_g.comp_snd.indicator hset
    have hswap := lintegral_lintegral_swap hF_meas
    have hL : ∫⁻ t in Set.Ioi 0, ∫⁻ s in Set.Ioi 0, F s t =
        ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (t * g t) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have hinner : ∫⁻ s in Set.Ioi 0, F s t =
          ∫⁻ _s in Set.Ioo 0 t, ENNReal.ofReal (g t) := by
        have hsub : Set.Ioo 0 t ⊆ Set.Ioi (0 : ℝ) := fun s hs => hs.1
        symm
        rw [← Set.inter_eq_self_of_subset_left hsub, ← Measure.restrict_restrict measurableSet_Ioo,
          ← lintegral_indicator measurableSet_Ioo]
        symm
        refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
        by_cases hst : s < t
        · simp [F, Set.indicator_of_mem (show (s, t) ∈ {q : ℝ × ℝ | q.1 < q.2} from hst),
            Set.indicator_of_mem (show s ∈ Set.Ioo 0 t from ⟨hs, hst⟩)]
        · simp [F, Set.indicator_of_notMem (show (s, t) ∉ {q : ℝ × ℝ | q.1 < q.2} from hst),
            Set.indicator_of_notMem (show s ∉ Set.Ioo 0 t from fun h => hst h.2)]
      rw [hinner, setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm,
        ← ENNReal.ofReal_mul ht.le]
    have hR : ∫⁻ s in Set.Ioi 0, ∫⁻ t in Set.Ioi 0, F s t =
        ∫⁻ s in Set.Ioi 0, ENNReal.ofReal (Real.exp (-a * cumRate η s)) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
      have hinner : ∫⁻ t in Set.Ioi 0, F s t = ∫⁻ t in Set.Ioi s, ENNReal.ofReal (g t) := by
        have hsub : Set.Ioi s ⊆ Set.Ioi (0 : ℝ) := fun t ht => lt_trans hs ht
        symm
        rw [← Set.inter_eq_self_of_subset_left hsub, ← Measure.restrict_restrict measurableSet_Ioi,
          ← lintegral_indicator measurableSet_Ioi]
        symm
        refine setLIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
        by_cases hst : s < t
        · simp [F, Set.indicator_of_mem (show (s, t) ∈ {q : ℝ × ℝ | q.1 < q.2} from hst),
            Set.indicator_of_mem (Set.mem_Ioi.mpr hst)]
        · simp [F, Set.indicator_of_notMem (show (s, t) ∉ {q : ℝ × ℝ | q.1 < q.2} from hst),
            Set.indicator_of_notMem (show t ∉ Set.Ioi s from hst)]
      rw [hinner, htail s hs]
    rw [← hL, ← hR, hswap]
  have hsurv_int : IntegrableOn (fun s => Real.exp (-a * cumRate η s)) (Set.Ioi 0) :=
    integrableOn_exp_cumRate hη hm
  have hRHS_lt_top : ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (t * g t) < ⊤ := by
    rw [htonelli]
    have h1 := ofReal_integral_eq_lintegral_ofReal hsurv_int
      (ae_of_all _ fun s => (Real.exp_pos _).le)
    rw [← h1]
    exact ENNReal.ofReal_lt_top
  have htg_meas : AEStronglyMeasurable (fun t => t * g t) (volume.restrict (Set.Ioi 0)) := by
    have hinv := aestronglyMeasurable_inv hη
    have hexp : AEStronglyMeasurable (fun t => t * a * Real.exp (-a * cumRate η t))
        (volume.restrict (Set.Ioi 0)) := by
      have hc : Continuous (fun t => t * a * Real.exp (-a * cumRate η (max t 0))) :=
        (continuous_id.mul continuous_const).mul
          (Real.continuous_exp.comp (continuous_const.mul (cumRate_max_continuous hη)))
      refine hc.aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      simp [max_eq_left ht.le]
    refine (hexp.mul hinv).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    simp [g, div_eq_mul_inv]; ring
  have htg_nonneg : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)] fun t => t * g t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg ht.le (mul_nonneg (div_nonneg ha.le (hη.pos t ht.le).le)
      (Real.exp_pos _).le)
  have htg_int : IntegrableOn (fun t => t * g t) (Set.Ioi 0) := by
    refine ⟨htg_meas, ?_⟩
    rw [HasFiniteIntegral]
    have heq : ∫⁻ t in Set.Ioi 0, ‖t * g t‖ₑ = ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (t * g t) := by
      refine lintegral_congr_ae ?_
      filter_upwards [htg_nonneg] with t ht
      rw [Real.eNorm_eq_ofReal ht]
    rwa [heq]
  rw [firstCoalMean_eq_integral]
  have hL_eq := integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun s => (Real.exp_pos (-a * cumRate η s)).le) hsurv_int.aestronglyMeasurable
  have hR_eq := integral_eq_lintegral_of_nonneg_ae htg_nonneg htg_int.aestronglyMeasurable
  have hfun_eq : (fun t => t * ((m.choose 2 : ℝ) / η t) *
      Real.exp (-(m.choose 2 : ℝ) * cumRate η t)) = fun t => t * g t := by
    funext t; simp [g, a, mul_assoc]
  rw [hfun_eq, show (fun t => Real.exp (-(m.choose 2 : ℝ) * cumRate η t)) =
    fun t => Real.exp (-a * cumRate η t) from rfl, hL_eq, hR_eq, htonelli]

/-! ### Theorem 2: class-length and total-length representations -/

private lemma tavareProb_eq_sum_exp (n : ℕ) (j : Fin (n - 1)) (u : ℝ) :
    tavareProb n (j.val + 2) u =
      ∑ m : Fin (n - 1), blockCountingRightEigen n (Fin.last n) (lineageIndex m) *
        blockCountingLeftEigen n (lineageIndex m) (lineageIndex j) *
        Real.exp (-((m.val + 2).choose 2 : ℝ) * u) := by
  change tavareProb (Fin.last n).val (lineageIndex j).val u = _
  rw [← exp_blockCountingGenerator_apply n u (Fin.last n) (lineageIndex j)
    (by change 1 ≤ j.val + 2; omega) (Fin.le_last _),
    exp_smul_blockCountingGenerator, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]
  refine (Finset.sum_of_injOn (s := (univ : Finset (Fin (n - 1))))
    (t := (univ : Finset (Fin (n + 1)))) lineageIndex ?_ ?_ ?_ ?_).symm
  · intro a _ b _ hab
    exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val hab))
  · simp
  · intro m _ hm
    have hm2 : m.val < 2 := by
      by_contra! hge
      apply hm
      refine ⟨⟨m.val - 2, by have := m.isLt; omega⟩, mem_univ _, Fin.ext ?_⟩
      exact Nat.sub_add_cancel hge
    have he : blockCountingLeftEigen n m (lineageIndex j) = 0 := by
      change (if m.val = 0 then (if j.val + 2 = 0 then 1 else 0) else
        if j.val + 2 ≤ m.val then _ else 0) = 0
      simp [show ¬ j.val + 2 ≤ m.val by omega]
    rw [he, mul_zero]
  · intro m _
    dsimp [blockCountingEigenvalue, lineageIndex]
    rw [mul_comm u]
    ring

private lemma integrableOn_tavareProb {η : ℝ → ℝ} (hη : Admissible η) {n k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    IntegrableOn (fun t => tavareProb n k (cumRate η t)) (Set.Ioi 0) := by
  let j : Fin (n - 1) := ⟨k - 2, by omega⟩
  have hj : j.val + 2 = k := Nat.sub_add_cancel hk2
  rw [← hj]
  simp_rw [tavareProb_eq_sum_exp n j]
  refine integrable_finsetSum _ fun m _ => ?_
  exact (integrableOn_exp_cumRate hη (by omega : 2 ≤ m.val + 2)).const_mul _

private lemma epochMean_eq_sum_firstCoalMean {η : ℝ → ℝ} (hη : Admissible η) {n : ℕ}
    (j : Fin (n - 1)) :
    epochMean η n (j.val + 2) =
      ∑ m : Fin (n - 1), blockCountingRightEigen n (Fin.last n) (lineageIndex m) *
        blockCountingLeftEigen n (lineageIndex m) (lineageIndex j) *
        firstCoalMean η (m.val + 2) := by
  unfold epochMean
  simp_rw [tavareProb_eq_sum_exp n j]
  rw [integral_finsetSum _ fun m _ =>
    (integrableOn_exp_cumRate hη (by omega : 2 ≤ m.val + 2)).const_mul _]
  refine sum_congr rfl fun m _ => ?_
  rw [integral_const_mul, firstCoalMean_eq_integral]

private lemma pairOccupation_pos_admissible {η : ℝ → ℝ} (hη : Admissible η) {n : ℕ} (hn : 2 ≤ n) :
    0 < epochMean η n 2 := by
  unfold epochMean
  let a (m : ℕ) := (m * ((m : ℝ) - 1) / 2 : ℝ)
  let w (m : ℕ) := (2 * (m : ℝ) - 1) * (-1) ^ (m - 2) * ((2 : ℕ).ascFactorial (m - 1) : ℝ) *
    (n.descFactorial m : ℝ) / ((2 : ℕ).factorial * ((m - 2).factorial : ℝ) * n.ascFactorial m)
  have expand (u : ℝ) : tavareProb n 2 u = ∑ m ∈ Icc 2 n, Real.exp (-(a m) * u) * w m := by
    apply sum_congr rfl
    intro m _
    dsimp [a, w]; ring_nf
  have hnpos : 0 < n := by omega
  obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero hnpos.ne'
  have hw : 0 < w 2 := by
    have hd : 0 < (n.descFactorial 2 : ℝ) := Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hn)
    have hu : 0 < (n.ascFactorial 2 : ℝ) := by rw [hl]; exact_mod_cast Nat.ascFactorial_pos l 2
    norm_num [w, Nat.ascFactorial, Nat.factorial] at *
    positivity
  have lim (m : ℕ) (hm : m ∈ Icc 2 n) :
      Tendsto (fun u : ℝ => Real.exp ((1 - a m) * u) * w m) atTop
        (𝓝 (if m = 2 then w 2 else 0)) := by
    by_cases e : m = 2
    · subst m; norm_num [a]
    · have h3 : (3 : ℝ) ≤ m := by exact_mod_cast (by have := (mem_Icc.mp hm).1; omega : 3 ≤ m)
      have hneg : 1 - a m < 0 := by dsimp [a]; nlinarith [sq_nonneg ((m : ℝ) - 3)]
      have hlim := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hneg)
      simpa [e] using hlim.mul_const (w m)
  have total := tendsto_finsetSum (Icc 2 n) lim
  simp only [sum_ite_eq', mem_Icc, le_refl, hn, and_self, ite_true] at total
  have eventuallyPos : ∀ᶠ t in atTop, 0 < tavareProb n 2 (cumRate η t) := by
    filter_upwards [(total.comp (cumRate_tendsto_atTop hη)).eventually_const_lt hw] with t ht
    set u := cumRate η t
    have e : Real.exp u * tavareProb n 2 u = ∑ m ∈ Icc 2 n, Real.exp ((1 - a m) * u) * w m := by
      rw [expand, mul_sum]
      exact sum_congr rfl fun m _ => by rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    change 0 < ∑ m ∈ Icc 2 n, Real.exp ((1 - a m) * u) * w m at ht
    exact pos_of_mul_pos_right (e.symm ▸ ht) (Real.exp_pos _).le
  obtain ⟨T, hT⟩ := eventually_atTop.mp eventuallyPos
  have hint := integrableOn_tavareProb hη le_rfl hn
  apply (setIntegral_pos_iff_support_of_nonneg_ae _ hint).mpr
  · apply lt_of_lt_of_le (b := volume (Set.Ioo (max T 0) (max T 0 + 1)))
    · simp [Real.volume_Ioo]
    · apply measure_mono
      intro t ht
      exact ⟨(hT t ((le_max_left _ _).trans ht.1.le)).ne', (le_max_right _ _).trans_lt ht.1⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact tavareProb_nonneg (mem_Icc.mpr ⟨by decide, hn⟩) (cumRate_nonneg hη ht.le)

private lemma sum_range_choose_left (m r : ℕ) :
    ∑ j ∈ range m, j.choose r = m.choose (r + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ, add_comm]

private lemma sum_sfsKernel_eq {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    ∑ b : Fin (n - 1), sfsKernel n (b.val + 1) k = (k : ℝ) := by
  simp only [sfsKernel, ← sum_div, ← mul_sum]
  have hsum_nat : ∑ b : Fin (n - 1), (n - (b.val + 1) - 1).choose (k - 2) =
      (n - 1).choose (k - 1) := by
    have h1 : ∑ b : Fin (n - 1), (n - (b.val + 1) - 1).choose (k - 2) =
        ∑ j ∈ range (n - 1), j.choose (k - 2) := by
      refine Finset.sum_bij (fun (b : Fin (n - 1)) _ => n - 1 - 1 - b.val) ?_ ?_ ?_ ?_
      · intro b _; simp only [mem_range]; omega
      · intro a _ b _ hab; exact Fin.ext (by have := a.isLt; have := b.isLt; omega)
      · intro j hj
        simp only [mem_range] at hj
        exact ⟨⟨n - 2 - j, by omega⟩, mem_univ _, by dsimp only; omega⟩
      · intro b _; congr 1; omega
    rw [h1, sum_range_choose_left]
    congr 1; omega
  have hpos : ((n - 1).choose (k - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  rw [← Nat.cast_sum, hsum_nat, mul_div_cancel_right₀ _ hpos]

/-- Equations (2)–(3): for an admissible `η` and `n ≥ 2`, every class length is positive,
`0 < L[n,b]` with `L[n,b] = classLength η n b` for `1 ≤ b < n`, and
`L[n,b] = ⟨c, W[n,b]⟩ = pairSum n c (classWeight n b)` with `c_m = firstCoalMean η m`. The
total is `Lₙ(η) = ⟨c, Vₙ⟩ = pairSum n c (treeWeight n)` and
`Lₙ(η) = ∑_{k=2}^{n} k * epochMean η n k`. -/
theorem classLength_representation {η : ℝ → ℝ} (hη : Admissible η) {n : ℕ} (hn : 2 ≤ n) :
    (∀ b : Fin (n - 1), 0 < classLength η n (b.val + 1) ∧
      classLength η n (b.val + 1) = pairSum n (firstCoalMean η) (classWeight n (b.val + 1))) ∧
    totalLength η n = pairSum n (firstCoalMean η) (treeWeight n) ∧
    totalLength η n = ∑ k ∈ Icc 2 n, k * epochMean η n k := by
  have hclass : ∀ b : Fin (n - 1), 0 < classLength η n (b.val + 1) ∧
      classLength η n (b.val + 1) = pairSum n (firstCoalMean η) (classWeight n (b.val + 1)) := by
    intro b
    constructor
    · change 0 < 2 / 2 * ∑ k ∈ Icc 2 n, sfsKernel n (b.val + 1) k * epochMean η n k
      rw [div_self (by norm_num : (2 : ℝ) ≠ 0), one_mul]
      have hker := SFSGrowth.sfsKernel_two_pos (n := n) (i := b.val + 1) (by omega)
        (by have := b.isLt; omega)
      apply sum_pos' _ ⟨2, mem_Icc.mpr ⟨le_rfl, hn⟩,
        mul_pos hker (pairOccupation_pos_admissible hη hn)⟩
      intro k hk
      apply mul_nonneg (SFSGrowth.sfsKernel_nonneg _ _ _)
      apply setIntegral_nonneg measurableSet_Ioi
      intro t ht
      exact tavareProb_nonneg (mem_Icc.mpr ⟨by have := (mem_Icc.mp hk).1; omega,
        (mem_Icc.mp hk).2⟩) (cumRate_nonneg hη ht.le)
    · have reindex : ∑ k ∈ Icc 2 n, sfsKernel n (b.val + 1) k * epochMean η n k =
          ∑ j : Fin (n - 1), sfsKernel n (b.val + 1) (j.val + 2) * epochMean η n (j.val + 2) := by
        symm
        refine sum_of_injOn (fun j : Fin (n - 1) => j.val + 2) ?_ ?_ ?_ (by simp)
        · intro a _ c _ hac; exact Fin.ext (Nat.add_right_cancel hac)
        · intro j _; exact mem_Icc.mpr ⟨by dsimp only; omega, by dsimp only; have := j.isLt; omega⟩
        · intro k hk hk'
          exfalso; apply hk'
          obtain ⟨h2, hkn⟩ := mem_Icc.mp hk
          exact ⟨⟨k - 2, by omega⟩, mem_univ _, Nat.sub_add_cancel h2⟩
      change 2 / 2 * ∑ k ∈ Icc 2 n, sfsKernel n (b.val + 1) k * epochMean η n k = _
      rw [div_self (by norm_num : (2 : ℝ) ≠ 0), one_mul, reindex]
      simp_rw [epochMean_eq_sum_firstCoalMean hη, mul_sum]
      rw [sum_comm, pairSum, sum_masked_eq_shifted]
      refine sum_congr rfl fun m _ => ?_
      rw [classWeight_eq_shifted, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      dsimp [lineageIndex]
      ring
  refine ⟨hclass, ?_, ?_⟩
  · unfold totalLength
    simp_rw [(hclass _).2, pairSum, treeWeight, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun m _ => ?_
    by_cases hm : 2 ≤ m.val <;> simp [hm]
  · unfold totalLength
    simp only [classLength, variableSFS, div_self (by norm_num : (2 : ℝ) ≠ 0), one_mul]
    rw [sum_comm]
    refine sum_congr rfl fun k hk => ?_
    obtain ⟨hk2, hkn⟩ := mem_Icc.mp hk
    rw [← sum_mul, sum_sfsKernel_eq hk2 hkn]

/-! ### Theorem 3: KL divergence bound by relative first-wait length -/

private lemma epochMean_le_of_cut {η ζ : ℝ → ℝ} (hη : Admissible η) (hζ : Admissible ζ)
    {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) {cut : ℝ} (hc : 0 ≤ cut)
    (hpre : Set.EqOn (cumRate η) (cumRate ζ) (Set.Ioc 0 cut))
    (hcut : cumRate η cut = cumRate ζ cut)
    (htail : ∀ t > cut, ∀ u > cut, η t ≤ ζ u) :
    epochMean η n k ≤ epochMean ζ n k := by
  have hsplit : ∀ {ξ : ℝ → ℝ}, Admissible ξ →
      epochMean ξ n k = (∫ t in Set.Ioc 0 cut, tavareProb n k (cumRate ξ t)) +
        (∫ t in Set.Ioi cut, tavareProb n k (cumRate ξ t)) := by
    intro ξ hξ
    unfold epochMean
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 cut ∪ Set.Ioi cut := by
      ext t
      simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro ht; by_cases htc : t ≤ cut
        · exact Or.inl ⟨ht, htc⟩
        · exact Or.inr (lt_of_not_ge htc)
      · rintro (⟨ht, _⟩ | ht)
        · exact ht
        · exact lt_of_le_of_lt hc ht
    have hdisj : Disjoint (Set.Ioc 0 cut) (Set.Ioi cut) := by
      rw [Set.disjoint_left]; intro t ht1 ht2; linarith [ht1.2, Set.mem_Ioi.mp ht2]
    have hint := integrableOn_tavareProb hξ hk2 hkn
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi
      (hint.mono_set fun t ht => ht.1)
      (hint.mono_set fun t ht => lt_of_le_of_lt hc ht)]
  rw [hsplit hη, hsplit hζ]
  have hpre_eq : ∫ t in Set.Ioc 0 cut, tavareProb n k (cumRate η t) =
      ∫ t in Set.Ioc 0 cut, tavareProb n k (cumRate ζ t) :=
    setIntegral_congr_fun measurableSet_Ioc fun t ht => by rw [hpre ht]
  rw [hpre_eq]
  refine add_le_add le_rfl ?_
  let C : ℝ := sInf (ζ '' Set.Ioi cut)
  have hne : (ζ '' Set.Ioi cut).Nonempty := ⟨ζ (cut + 1), cut + 1, by simp, rfl⟩
  have hbdd : BddBelow (ζ '' Set.Ioi cut) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact (hζ.pos u (le_trans hc (le_of_lt hu))).le
  have hηC : ∀ t > cut, η t ≤ C := by
    intro t ht
    refine le_csInf hne ?_
    rintro _ ⟨u, hu, rfl⟩
    exact htail t ht u hu
  have hCζ : ∀ u > cut, C ≤ ζ u := fun u hu => csInf_le hbdd ⟨u, hu, rfl⟩
  have hnonneg : ∀ {ξ : ℝ → ℝ}, Admissible ξ →
      0 ≤ᵐ[volume.restrict (Set.Ioi cut)] fun t => tavareProb n k (cumRate ξ t) := by
    intro ξ hξ
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact tavareProb_nonneg (mem_Icc.mpr ⟨by omega, hkn⟩)
      (cumRate_nonneg hξ (le_trans hc (le_of_lt ht)))
  have hint_tail : ∀ {ξ : ℝ → ℝ}, Admissible ξ →
      IntegrableOn (fun t => tavareProb n k (cumRate ξ t)) (Set.Ioi cut) := fun hξ =>
    (integrableOn_tavareProb hξ hk2 hkn).mono_set fun t ht => lt_of_le_of_lt hc ht
  rw [integral_eq_lintegral_of_nonneg_ae (hnonneg hη) (hint_tail hη).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (hnonneg hζ) (hint_tail hζ).aestronglyMeasurable]
  apply ENNReal.toReal_mono
  · rw [← ofReal_integral_eq_lintegral_ofReal (hint_tail hζ) (hnonneg hζ)]
    exact ENNReal.ofReal_lt_top.ne
  · let φ : ℝ → ENNReal := Set.indicator (Set.Ioi (cumRate η cut))
      (fun r => ENNReal.ofReal (C * tavareProb n k r))
    have hφ_meas : Measurable φ := by
      have hcont : Continuous (fun r => C * tavareProb n k r) := by
        let j : Fin (n - 1) := ⟨k - 2, by omega⟩
        have hj : j.val + 2 = k := Nat.sub_add_cancel hk2
        rw [← hj]
        simp_rw [tavareProb_eq_sum_exp n j]
        exact continuous_const.mul (continuous_finsetSum _ fun m _ =>
          continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
      exact (ENNReal.measurable_ofReal.comp hcont.measurable).indicator measurableSet_Ioi
    have hchg : ∀ {ξ : ℝ → ℝ} (hξ : Admissible ξ) (hce : cumRate ξ cut = cumRate η cut),
        ∫⁻ t in Set.Ioi cut, ENNReal.ofReal (C / ξ t * tavareProb n k (cumRate ξ t)) =
          ∫⁻ r in Set.Ioi 0, φ r := by
      intro ξ hξ hce
      rw [← lintegral_inv_mul_comp_cumRate hξ hφ_meas]
      have hsub : Set.Ioi cut ⊆ Set.Ioi (0 : ℝ) := fun t ht => lt_of_le_of_lt hc ht
      rw [← Set.inter_eq_self_of_subset_left hsub, ← Measure.restrict_restrict measurableSet_Ioi,
        ← lintegral_indicator measurableSet_Ioi]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have hiff : cut < t ↔ cumRate η cut < cumRate ξ t := by
        rw [← hce]
        constructor
        · intro hct; exact cumRate_strictMonoOn hξ hc ht.le hct
        · intro hR
          by_contra hle; push Not at hle
          have := (cumRate_strictMonoOn hξ).monotoneOn ht.le hc hle
          linarith
      by_cases hct : cut < t
      · have hR := hiff.mp hct
        simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr hct), φ,
          Set.indicator_of_mem (Set.mem_Ioi.mpr hR)]
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (hξ.pos t ht.le).le)]
        congr 1; ring
      · have hR := mt hiff.mpr hct
        simp [Set.indicator_of_notMem (show t ∉ Set.Ioi cut from hct), φ,
          Set.indicator_of_notMem (show cumRate ξ t ∉ Set.Ioi (cumRate η cut) from hR)]
    calc ∫⁻ t in Set.Ioi cut, ENNReal.ofReal (tavareProb n k (cumRate η t))
        ≤ ∫⁻ t in Set.Ioi cut, ENNReal.ofReal (C / η t * tavareProb n k (cumRate η t)) := by
          refine setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun t ht => ?_)
          apply ENNReal.ofReal_le_ofReal
          have htp := tavareProb_nonneg (m := n) (j := k) (mem_Icc.mpr ⟨by omega, hkn⟩)
            (cumRate_nonneg hη (le_trans hc ht.le))
          have h1 : 1 ≤ C / η t := (one_le_div (hη.pos t (le_trans hc ht.le))).mpr (hηC t ht)
          nlinarith
      _ = ∫⁻ r in Set.Ioi 0, φ r := hchg hη rfl
      _ = ∫⁻ u in Set.Ioi cut, ENNReal.ofReal (C / ζ u * tavareProb n k (cumRate ζ u)) :=
          (hchg hζ hcut.symm).symm
      _ ≤ ∫⁻ u in Set.Ioi cut, ENNReal.ofReal (tavareProb n k (cumRate ζ u)) := by
          refine setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun u hu => ?_)
          apply ENNReal.ofReal_le_ofReal
          have htp := tavareProb_nonneg (m := n) (j := k) (mem_Icc.mpr ⟨by omega, hkn⟩)
            (cumRate_nonneg hζ (le_trans hc hu.le))
          have h1 : C / ζ u ≤ 1 := (div_le_one (hζ.pos u (le_trans hc hu.le))).mpr (hCζ u hu)
          nlinarith

private lemma siteDivergence_eq_sum {η ζ : ℝ → ℝ} (hη : Admissible η) (hζ : Admissible ζ)
    {n : ℕ} (hn : 2 ≤ n) :
    siteDivergence η ζ n =
      ((∑ b : Fin (n - 1), siteMass η n b * Real.log (siteMass η n b / siteMass ζ n b) : ℝ) :
        EReal) := by
  have hη_pos : ∀ b : Fin (n - 1), 0 < classLength η n (b.val + 1) :=
    fun b => ((classLength_representation hη hn).1 b).1
  have hζ_pos : ∀ b : Fin (n - 1), 0 < classLength ζ n (b.val + 1) :=
    fun b => ((classLength_representation hζ hn).1 b).1
  have : IsProbabilityMeasure (siteLaw η n) := isProbabilityMeasure_siteLaw_of_pos hn hη_pos
  have : IsProbabilityMeasure (siteLaw ζ n) := isProbabilityMeasure_siteLaw_of_pos hn hζ_pos
  have hb0 : Fin (n - 1) := ⟨0, by omega⟩
  have hLη : 0 < totalLength η n :=
    sum_pos' (fun b _ => (hη_pos b).le) ⟨hb0, mem_univ hb0, hη_pos hb0⟩
  have hLζ : 0 < totalLength ζ n :=
    sum_pos' (fun b _ => (hζ_pos b).le) ⟨hb0, mem_univ hb0, hζ_pos hb0⟩
  have hqη : ∀ b, 0 < siteMass η n b := fun b => div_pos (hη_pos b) hLη
  have hqζ : ∀ b, 0 < siteMass ζ n b := fun b => div_pos (hζ_pos b) hLζ
  have hac : siteLaw η n ≪ siteLaw ζ n := by
    intro S hS
    have hempty : S = ∅ := by
      by_contra hne
      obtain ⟨b, hb⟩ := Set.nonempty_iff_ne_empty.mpr hne
      have h1 := measure_mono (μ := siteLaw ζ n) (Set.singleton_subset_iff.mpr hb)
      rw [hS, siteLaw_singleton] at h1
      exact (ENNReal.ofReal_pos.mpr (hqζ b)).ne' (nonpos_iff_eq_zero.mp h1)
    rw [hempty, measure_empty]
  have hkl_ne_top := InformationTheory.klDiv_ne_top hac Integrable.of_finite
  have htoReal : (InformationTheory.klDiv (siteLaw η n) (siteLaw ζ n)).toReal =
      ∑ b : Fin (n - 1), siteMass η n b * Real.log (siteMass η n b / siteMass ζ n b) := by
    rw [InformationTheory.toReal_klDiv_eq_sum hac (by simp)]
    refine sum_congr rfl fun b _ => ?_
    simp only [measureReal_def, siteLaw_singleton, ENNReal.toReal_ofReal (hqη b).le,
      ENNReal.toReal_ofReal (hqζ b).le]
  unfold siteDivergence
  rw [← ENNReal.ofReal_toReal hkl_ne_top, htoReal, EReal.coe_ennreal_ofReal]
  have hnn : 0 ≤ (InformationTheory.klDiv (siteLaw η n) (siteLaw ζ n)).toReal :=
    ENNReal.toReal_nonneg
  rw [htoReal] at hnn
  rw [max_eq_left hnn]

/-- Theorem 1, equation (6): let `η` and `ζ` be admissible histories that coincide on
`[0, cut]`, with `η(t) ≤ ζ(u)` for every pair `t, u > cut` (not merely at equal times). Then
for every `n ≥ 2`, `D(q^η ‖ q^ζ) ≤ ⟨c^ζ − c^η, Vₙ⟩ / Lₙ(η)`, where the right side is
`relativeFirstWaitLength η ζ n` and `D` is `siteDivergence`, taken from the first one-site
law to the second: the relative change of the first-wait total length. -/
theorem klDiv_siteLaw_le_relativeLength {η ζ : ℝ → ℝ} (hη : Admissible η)
    (hζ : Admissible ζ) {n : ℕ} (hn : 2 ≤ n) {cut : ℝ} (hc : 0 ≤ cut)
    (hpre : Set.EqOn η ζ (Set.Icc 0 cut)) (htail : ∀ t > cut, ∀ u > cut, η t ≤ ζ u) :
    siteDivergence η ζ n ≤ (relativeFirstWaitLength η ζ n : EReal) := by
  have hcum_pre : Set.EqOn (cumRate η) (cumRate ζ) (Set.Icc 0 cut) := by
    intro t ht
    unfold cumRate
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le ht.1] at hs
    rw [hpre ⟨hs.1, le_trans hs.2 ht.2⟩]
  have hepoch : ∀ k ∈ Icc 2 n, epochMean η n k ≤ epochMean ζ n k := fun k hk =>
    epochMean_le_of_cut hη hζ (mem_Icc.mp hk).1 (mem_Icc.mp hk).2 hc
      (fun t ht => hcum_pre ⟨ht.1.le, ht.2⟩) (hcum_pre ⟨hc, le_rfl⟩) htail
  have hclass_le : ∀ b : Fin (n - 1),
      classLength η n (b.val + 1) ≤ classLength ζ n (b.val + 1) := by
    intro b
    simp only [classLength, variableSFS, div_self (by norm_num : (2 : ℝ) ≠ 0), one_mul]
    exact sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hepoch k hk)
      (SFSGrowth.sfsKernel_nonneg _ _ _)
  have hη_rep := classLength_representation hη hn
  have hζ_rep := classLength_representation hζ hn
  have hb0 : Fin (n - 1) := ⟨0, by omega⟩
  have hLη : 0 < totalLength η n :=
    sum_pos' (fun b _ => (hη_rep.1 b).1.le) ⟨hb0, mem_univ hb0, (hη_rep.1 hb0).1⟩
  have hLζ : 0 < totalLength ζ n :=
    sum_pos' (fun b _ => (hζ_rep.1 b).1.le) ⟨hb0, mem_univ hb0, (hζ_rep.1 hb0).1⟩
  rw [siteDivergence_eq_sum hη hζ hn, EReal.coe_le_coe_iff]
  have hsum_q : ∑ b : Fin (n - 1), siteMass η n b = 1 := sum_siteMass hLη.ne'
  have hterm : ∀ b : Fin (n - 1),
      siteMass η n b * Real.log (siteMass η n b / siteMass ζ n b) ≤
        siteMass η n b * Real.log (totalLength ζ n / totalLength η n) := by
    intro b
    have hqη_pos : 0 < siteMass η n b := div_pos (hη_rep.1 b).1 hLη
    have hratio : siteMass η n b / siteMass ζ n b =
        (classLength η n (b.val + 1) / classLength ζ n (b.val + 1)) *
          (totalLength ζ n / totalLength η n) := by
      simp only [siteMass]
      field_simp [hLη.ne', hLζ.ne', (hζ_rep.1 b).1.ne']
    rw [hratio, Real.log_mul (div_pos (hη_rep.1 b).1 (hζ_rep.1 b).1).ne'
      (div_pos hLζ hLη).ne', mul_add]
    have hlog_le : Real.log (classLength η n (b.val + 1) / classLength ζ n (b.val + 1)) ≤ 0 :=
      Real.log_nonpos (div_nonneg (hη_rep.1 b).1.le (hζ_rep.1 b).1.le)
        ((div_le_one (hζ_rep.1 b).1).mpr (hclass_le b))
    nlinarith
  have hrel : relativeFirstWaitLength η ζ n =
      (totalLength ζ n - totalLength η n) / totalLength η n := by
    unfold relativeFirstWaitLength
    congr 1
    rw [hζ_rep.2.1, hη_rep.2.1]
    unfold pairSum
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun m _ => ?_
    by_cases hm : 2 ≤ m.val <;> simp [hm, sub_mul]
  calc ∑ b : Fin (n - 1), siteMass η n b * Real.log (siteMass η n b / siteMass ζ n b)
      ≤ ∑ b : Fin (n - 1), siteMass η n b * Real.log (totalLength ζ n / totalLength η n) :=
        sum_le_sum fun b _ => hterm b
    _ = Real.log (totalLength ζ n / totalLength η n) := by rw [← sum_mul, hsum_q, one_mul]
    _ ≤ totalLength ζ n / totalLength η n - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hLζ hLη)
    _ = (totalLength ζ n - totalLength η n) / totalLength η n := by field_simp [hLη.ne']
    _ = relativeFirstWaitLength η ζ n := hrel.symm

/-! ### Theorem 4: constant population size lengths -/

private lemma admissible_const {N : ℝ} (hN : 0 < N) : Admissible (fun _ => N) := by
  refine ⟨fun _ _ => hN, fun _ _ => intervalIntegrable_const, ?_⟩
  have hcum : ∀ t : ℝ, cumRate (fun _ => N) t = t / N := fun t => by
    simp [cumRate, div_eq_mul_inv]
  simp_rw [hcum, show ∀ t : ℝ, -(t / N) = (-N⁻¹) * t by intro t; ring]
  exact integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (inv_pos.mpr hN)) 0

private lemma integral_tavareProb_eq_inv_choose_two {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    ∫ r in Set.Ioi (0 : ℝ), tavareProb n k r = ((k.choose 2 : ℕ) : ℝ)⁻¹ := by
  have h1 : Admissible (fun _ => (1 : ℝ)) := admissible_const one_pos
  have hcum1 : ∀ t : ℝ, cumRate (fun _ => (1 : ℝ)) t = t := fun t => by simp [cumRate]
  let v : Fin (n + 1) → ℝ := fun j =>
    if 2 ≤ j.val then ∑ m : Fin (n + 1), if 2 ≤ m.val then
      blockCountingRightEigen n (Fin.last n) m * ((m.val.choose 2 : ℕ) : ℝ)⁻¹ *
        blockCountingLeftEigen n m j else 0 else 0
  have hv_eq : ∀ j : Fin (n + 1), 2 ≤ j.val →
      ∫ r in Set.Ioi (0 : ℝ), tavareProb n j.val r = v j := by
    intro j hj
    let j' : Fin (n - 1) := ⟨j.val - 2, by have := j.isLt; omega⟩
    have hj' : j'.val + 2 = j.val := Nat.sub_add_cancel hj
    have hlj : lineageIndex j' = j := Fin.ext hj'
    have he := epochMean_eq_sum_firstCoalMean h1 (n := n) j'
    unfold epochMean at he
    simp_rw [hcum1, hj'] at he
    rw [he]
    simp only [v, hj, ite_true, sum_masked_eq_shifted]
    refine sum_congr rfl fun m _ => ?_
    have hcm : firstCoalMean (fun _ => (1 : ℝ)) (m.val + 2) =
        (((m.val + 2).choose 2 : ℕ) : ℝ)⁻¹ := by
      rw [firstCoalMean_eq_integral]
      simp_rw [hcum1]
      have ha : 0 < (((m.val + 2).choose 2 : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      rw [integral_exp_mul_Ioi (neg_lt_zero.mpr ha) 0]
      simp
    rw [hcm, hlj]
    dsimp [lineageIndex]
    ring
  have hvG : ∀ j : Fin (n + 1), 2 ≤ j.val →
      ∑ i : Fin (n + 1), v i * blockCountingGenerator n i j =
        if j = Fin.last n then -1 else 0 := by
    intro j hj
    have h1' : ∑ i : Fin (n + 1), v i * blockCountingGenerator n i j =
        ∑ m : Fin (n + 1), if 2 ≤ m.val then
          blockCountingRightEigen n (Fin.last n) m * ((m.val.choose 2 : ℕ) : ℝ)⁻¹ *
            ∑ i : Fin (n + 1), blockCountingLeftEigen n m i * blockCountingGenerator n i j
        else 0 := by
      have hG0 : ∀ i : Fin (n + 1), i.val < 2 → blockCountingGenerator n i j = 0 := by
        intro i hi
        simp only [blockCountingGenerator, Matrix.of_apply]
        split_ifs <;> first | rfl | omega
      calc ∑ i : Fin (n + 1), v i * blockCountingGenerator n i j
          = ∑ i : Fin (n + 1), (∑ m : Fin (n + 1), if 2 ≤ m.val then
              blockCountingRightEigen n (Fin.last n) m * ((m.val.choose 2 : ℕ) : ℝ)⁻¹ *
                blockCountingLeftEigen n m i else 0) * blockCountingGenerator n i j := by
            refine sum_congr rfl fun i _ => ?_
            by_cases hi : 2 ≤ i.val
            · simp [v, hi]
            · simp [v, hi, hG0 i (by omega)]
        _ = ∑ m : Fin (n + 1), if 2 ≤ m.val then
              blockCountingRightEigen n (Fin.last n) m * ((m.val.choose 2 : ℕ) : ℝ)⁻¹ *
                ∑ i : Fin (n + 1), blockCountingLeftEigen n m i * blockCountingGenerator n i j
            else 0 := by
            simp_rw [sum_mul]
            rw [sum_comm]
            refine sum_congr rfl fun m _ => ?_
            by_cases hm : 2 ≤ m.val
            · simp only [hm, ite_true, mul_sum]
              exact sum_congr rfl fun i _ => by ring
            · simp [hm]
    rw [h1']
    have hLG := blockCountingLeftEigen_mul_generator n
    have hstep : ∀ m : Fin (n + 1),
        (if 2 ≤ m.val then
          blockCountingRightEigen n (Fin.last n) m * ((m.val.choose 2 : ℕ) : ℝ)⁻¹ *
            ∑ i : Fin (n + 1), blockCountingLeftEigen n m i * blockCountingGenerator n i j
        else 0) =
        -(blockCountingRightEigen n (Fin.last n) m * blockCountingLeftEigen n m j) := by
      intro m
      by_cases hm : 2 ≤ m.val
      · simp only [hm, ite_true]
        have hmul : ∑ i : Fin (n + 1), blockCountingLeftEigen n m i *
            blockCountingGenerator n i j =
            (blockCountingLeftEigen n * blockCountingGenerator n) m j := rfl
        rw [hmul, hLG, Matrix.diagonal_mul]
        have ha : ((m.val.choose 2 : ℕ) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.choose_pos hm).ne'
        dsimp [blockCountingEigenvalue]
        field_simp [ha]
      · simp only [hm, ite_false]
        have hL0 : blockCountingLeftEigen n m j = 0 := by
          change (if m.val = 0 then (if j.val = 0 then 1 else 0) else
            if j.val ≤ m.val then _ else 0) = 0
          simp [show ¬ j.val ≤ m.val by omega, show j.val ≠ 0 by omega]
        rw [hL0, mul_zero, neg_zero]
    simp_rw [hstep, sum_neg_distrib]
    have hVW : blockCountingRightEigen n * blockCountingLeftEigen n = 1 :=
      mul_eq_one_comm.mp (blockCountingLeftEigen_mul_rightEigen n)
    have hentry : ∑ m : Fin (n + 1), blockCountingRightEigen n (Fin.last n) m *
        blockCountingLeftEigen n m j =
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (Fin.last n) j := by
      rw [← hVW]; rfl
    rw [hentry, Matrix.one_apply]
    by_cases hje : j = Fin.last n
    · subst hje; simp
    · simp [Ne.symm hje, hje]
  have hval : ∀ d : ℕ, d ≤ n - 2 →
      v ⟨n - d, by omega⟩ = (((n - d).choose 2 : ℕ) : ℝ)⁻¹ := by
    intro d
    induction d with
    | zero =>
      intro _
      have hG := hvG (Fin.last n) (by change 2 ≤ n; omega)
      simp only [ite_true] at hG
      have honly : ∑ i : Fin (n + 1), v i * blockCountingGenerator n i (Fin.last n) =
          v (Fin.last n) * (-((n.choose 2 : ℕ) : ℝ)) := by
        rw [Finset.sum_eq_single (Fin.last n)]
        · simp only [blockCountingGenerator, Matrix.of_apply, Fin.val_last,
            show n + 1 ≠ n by omega, ite_false, ite_true]
        · intro i _ hi
          have hlt : i.val < n :=
            lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) (fun h => hi (Fin.ext h))
          have h0 : blockCountingGenerator n i (Fin.last n) = 0 := by
            simp only [blockCountingGenerator, Matrix.of_apply, Fin.val_last]
            split_ifs <;> first | rfl | omega
          rw [h0, mul_zero]
        · simp
      rw [honly] at hG
      have ha : ((n.choose 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      have hlast : (⟨n - 0, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simp)
      rw [hlast, Nat.sub_zero]
      field_simp [ha] at hG ⊢
      linarith
    | succ d ih =>
      intro hd
      have hih := ih (by omega)
      let j : Fin (n + 1) := ⟨n - (d + 1), by omega⟩
      let j1 : Fin (n + 1) := ⟨n - d, by omega⟩
      have hG := hvG j (by dsimp [j]; omega)
      have hjne : j ≠ Fin.last n := by
        intro h; have := congrArg Fin.val h; simp only [Fin.val_last, j] at this; omega
      simp only [hjne, ite_false] at hG
      have hpair : ∑ i : Fin (n + 1), v i * blockCountingGenerator n i j =
          v j * (-((j.val.choose 2 : ℕ) : ℝ)) + v j1 * ((j1.val.choose 2 : ℕ) : ℝ) := by
        rw [Finset.sum_eq_add j j1]
        · have hGj : blockCountingGenerator n j j = -((j.val.choose 2 : ℕ) : ℝ) := by
            simp [blockCountingGenerator]
          have hGj1 : blockCountingGenerator n j1 j = ((j1.val.choose 2 : ℕ) : ℝ) := by
            simp only [blockCountingGenerator, Matrix.of_apply, j, j1]
            split_ifs <;> first | rfl | omega
          rw [hGj, hGj1]
        · intro h; have := congrArg Fin.val h; dsimp [j, j1] at this; omega
        · intro i _ ⟨hij, hij1⟩
          have hi1 : i.val ≠ j.val := fun h => hij (Fin.ext h)
          have hi2 : i.val ≠ j1.val := fun h => hij1 (Fin.ext h)
          have h0 : blockCountingGenerator n i j = 0 := by
            simp only [blockCountingGenerator, Matrix.of_apply]
            split_ifs <;> first | rfl | (dsimp [j, j1] at *; omega)
          rw [h0, mul_zero]
        · simp
        · simp
      rw [hpair, hih] at hG
      have ha1 : ((j1.val.choose 2 : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by dsimp [j1]; omega)).ne'
      have haj : ((j.val.choose 2 : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by dsimp [j]; omega)).ne'
      have hsimp : (((n - d).choose 2 : ℕ) : ℝ)⁻¹ * ((j1.val.choose 2 : ℕ) : ℝ) = 1 :=
        inv_mul_cancel₀ ha1
      rw [hsimp] at hG
      change v j = (((j.val).choose 2 : ℕ) : ℝ)⁻¹
      field_simp [haj] at hG ⊢
      linarith
  have hk_eq := hv_eq ⟨k, by omega⟩ hk2
  rw [hk_eq]
  have hkd := hval (n - k) (by omega)
  have hfin : (⟨k, by omega⟩ : Fin (n + 1)) = ⟨n - (n - k), by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  rw [hfin, hkd, show n - (n - k) = k by omega]

/-- Equations (4) and (5) at constant size `N > 0` and `n ≥ 2`:
`classLength (fun _ => N) n b = 2N/b` for `1 ≤ b < n`, and
`totalLength (fun _ => N) n = 2N H_{n-1}` with `H_{n-1} = tajimaA1 n`. Neither expression is a
class probability. -/
theorem constant_lengths {N : ℝ} (hN : 0 < N) {n : ℕ} (hn : 2 ≤ n) :
    (∀ b : Fin (n - 1), classLength (fun _ => N) n (b.val + 1) = 2 * N / (b.val + 1 : ℕ)) ∧
      totalLength (fun _ => N) n = 2 * N * tajimaA1 n := by
  have hepoch : ∀ k ∈ Icc 2 n, epochMean (fun _ => N) n k = N * ((k.choose 2 : ℕ) : ℝ)⁻¹ := by
    intro k hk
    obtain ⟨hk2, hkn⟩ := mem_Icc.mp hk
    unfold epochMean
    have hcum : ∀ t : ℝ, cumRate (fun _ => N) t = N⁻¹ * t := fun t => by
      simp [cumRate, mul_comm]
    simp_rw [hcum]
    rw [MeasureTheory.integral_comp_mul_left_Ioi (fun r => tavareProb n k r) 0 (inv_pos.mpr hN)]
    simp only [mul_zero, inv_inv, smul_eq_mul, integral_tavareProb_eq_inv_choose_two hk2 hkn]
  have hclass : ∀ b : Fin (n - 1),
      classLength (fun _ => N) n (b.val + 1) = 2 * N / (b.val + 1 : ℕ) := by
    intro b
    have h1 : classLength (fun _ => N) n (b.val + 1) =
        N * variableSFS 2 n (fun k => ((k.choose 2 : ℕ) : ℝ)⁻¹) (b.val + 1) := by
      simp only [classLength, variableSFS, mul_sum]
      refine sum_congr rfl fun k hk => ?_
      rw [hepoch k hk]
      ring
    rw [h1, variableSFS_inv_choose_two 2 (by omega) (by have := b.isLt; omega)]
    ring
  refine ⟨hclass, ?_⟩
  unfold totalLength tajimaA1
  simp_rw [hclass, div_eq_mul_inv, ← mul_sum]
  congr 1
  refine sum_of_injOn (fun b : Fin (n - 1) => b.val + 1) ?_ ?_ ?_ (by simp)
  · intro a _ c _ hac; exact Fin.ext (Nat.add_right_cancel hac)
  · intro b _; exact mem_Ico.mpr ⟨by dsimp only; omega, by dsimp only; have := b.isLt; omega⟩
  · intro i hi hi'
    exfalso; apply hi'
    obtain ⟨hi1, hin⟩ := mem_Ico.mp hi
    exact ⟨⟨i - 1, by omega⟩, mem_univ _, Nat.sub_add_cancel hi1⟩

/-! ### Theorem 5: bottleneck total-length bounds -/

private lemma ascFactorial_mul_factorial (j r : ℕ) :
    (j + 1).ascFactorial r * j.factorial = (j + r).factorial := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.ascFactorial_succ, mul_assoc, ih, show j + (r + 1) = (j + r) + 1 by omega,
      Nat.factorial_succ]
    ring

private lemma sum_mul_leftEigen_eq {n m : ℕ} (hm2 : 2 ≤ m) (hmn : m ≤ n) :
    ∑ k ∈ Icc 1 m, (k : ℝ) *
      (if hk : k ≤ n then blockCountingLeftEigen n ⟨m, by omega⟩ ⟨k, by omega⟩ else 0) =
      2 * (m : ℝ) - 1 := by
  let d : ℕ := m - 1
  have hmd : m = d + 1 := by omega
  have hpoly : ∑ j ∈ range (d + 1), ((-1 : ℝ) ^ (d - j) * (d.choose j : ℝ) *
      ((d + j).choose d : ℝ)) = 1 := by
    let P : Polynomial ℝ := (1 + Polynomial.X) ^ d * Polynomial.X ^ d
    have hL : P.coeff d = 1 := by
      simp only [P, Polynomial.coeff_mul_X_pow', le_refl, ite_true, Nat.sub_self,
        Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_one, Polynomial.eval_X, add_zero, one_pow]
    have hX : Polynomial.X = (1 + Polynomial.X : Polynomial ℝ) + (-1 : Polynomial ℝ) := by ring
    have hXpow : (Polynomial.X : Polynomial ℝ) ^ d =
        ∑ j ∈ range (d + 1),
          ((1 + Polynomial.X : Polynomial ℝ) ^ j * (-1 : Polynomial ℝ) ^ (d - j) *
            (d.choose j : Polynomial ℝ)) := by
      conv_lhs => rw [hX]
      rw [add_pow]
    have hR : P = ∑ j ∈ range (d + 1),
        ((-1 : ℝ) ^ (d - j) * (d.choose j : ℝ)) • (1 + Polynomial.X) ^ (d + j) := by
      simp only [P, hXpow, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [Polynomial.smul_eq_C_mul, Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_neg,
        Polynomial.C_1, Polynomial.C_eq_natCast, pow_add]
      ring
    have hcoeff := congrArg (Polynomial.lcoeff ℝ d) hR
    simp only [Polynomial.lcoeff_apply, map_sum] at hcoeff
    rw [hL] at hcoeff
    trans (∑ j ∈ range (d + 1),
      ((((-1 : ℝ) ^ (d - j) * (d.choose j : ℝ)) •
        (1 + Polynomial.X : Polynomial ℝ) ^ (d + j)) : Polynomial ℝ).coeff d)
    · refine sum_congr rfl fun j _ => ?_
      rw [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul,
        add_comm (1 : Polynomial ℝ) Polynomial.X, Polynomial.coeff_X_add_one_pow]
    · exact hcoeff.symm
  have hreindex : ∑ k ∈ Icc 1 m, (k : ℝ) *
      (if hk : k ≤ n then blockCountingLeftEigen n ⟨m, by omega⟩ ⟨k, by omega⟩ else 0) =
      (2 * (m : ℝ) - 1) * ∑ j ∈ range (d + 1),
        ((-1 : ℝ) ^ (d - j) * (d.choose j : ℝ) * ((d + j).choose d : ℝ)) := by
    rw [mul_sum]
    refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk; simp only [mem_Icc] at hk; simp only [mem_range]; omega
    · intro a ha b hb hab; simp only [mem_Icc] at ha hb; omega
    · intro j hj; simp only [mem_range] at hj
      exact ⟨j + 1, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      obtain ⟨hk1, hkm⟩ := mem_Icc.mp hk
      let j := k - 1
      have hkj : k = j + 1 := by omega
      have hdm : d - j = m - k := by omega
      have hkn : k ≤ n := le_trans hkm hmn
      simp only [dite_eq_left hkn]
      change (k : ℝ) * (if m = 0 then (if k = 0 then 1 else 0) else
        if k ≤ m then (2 * (m : ℝ) - 1) * (-1) ^ (m - k) * ((k.ascFactorial (m - 1) : ℕ) : ℝ) /
          ((k.factorial : ℝ) * ((m - k).factorial : ℝ)) else 0) = _
      simp only [show m ≠ 0 by omega, ite_false, hkm, ite_true]
      have hfac_asc : (k.ascFactorial (m - 1) : ℝ) =
          (((d + j).factorial : ℝ)) / (j.factorial : ℝ) := by
        have hnat : k.ascFactorial (m - 1) * j.factorial = (d + j).factorial := by
          have h1 := ascFactorial_mul_factorial j (m - 1)
          have h2 : j + (m - 1) = d + j := by omega
          simpa [h2, ← hkj] using h1
        have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
        rw [eq_div_iff hjf, ← Nat.cast_mul, hnat]
      have hchoose1 : (d.choose j : ℝ) =
          (d.factorial : ℝ) / ((j.factorial : ℝ) * ((d - j).factorial : ℝ)) := by
        rw [Nat.cast_choose ℝ (by omega : j ≤ d)]
      have hchoose2 : ((d + j).choose d : ℝ) =
          ((d + j).factorial : ℝ) / ((d.factorial : ℝ) * (j.factorial : ℝ)) := by
        rw [Nat.cast_choose ℝ (by omega : d ≤ d + j), Nat.add_sub_cancel_left]
      have hkf : (k.factorial : ℝ) = (k : ℝ) * (j.factorial : ℝ) := by
        rw [hkj, Nat.factorial_succ, Nat.cast_mul]
      have hkf0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hjf0 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      have hdf0 : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
      have hdjf0 : ((d - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [hfac_asc, hchoose1, hchoose2, hkf, hdm]
      field_simp [hkf0, hjf0, hdf0, hdjf0]
  rw [hreindex, hpoly, mul_one]

private lemma treeWeight_nonneg {n : ℕ} (hn : 2 ≤ n) {m : Fin (n + 1)} (hm : 2 ≤ m.val) :
    0 ≤ treeWeight n m := by
  have hmn : m.val ≤ n := Nat.lt_succ_iff.mp m.isLt
  unfold treeWeight
  simp_rw [classWeight]
  rw [sum_comm]
  let fL : ℕ → ℝ := fun k =>
    if hk : k ≤ n then blockCountingLeftEigen n m ⟨k, by omega⟩ else 0
  have h1 : ∑ k : Fin (n + 1), ∑ b : Fin (n - 1), (if 2 ≤ k.val then sfsKernel n (b.val + 1) k *
      (blockCountingRightEigen n (Fin.last n) m * blockCountingLeftEigen n m k) else 0) =
      blockCountingRightEigen n (Fin.last n) m * ∑ k ∈ Icc 2 m.val, (k : ℝ) * fL k := by
    rw [mul_sum]
    have hstep : ∀ k : Fin (n + 1),
        (∑ b : Fin (n - 1), if 2 ≤ k.val then sfsKernel n (b.val + 1) k *
          (blockCountingRightEigen n (Fin.last n) m * blockCountingLeftEigen n m k) else 0) =
        if 2 ≤ k.val then (k : ℝ) * (blockCountingRightEigen n (Fin.last n) m *
          blockCountingLeftEigen n m k) else 0 := by
      intro k
      by_cases hk : 2 ≤ k.val
      · simp only [hk, ite_true, ← sum_mul,
          sum_sfsKernel_eq hk (Nat.lt_succ_iff.mp k.isLt)]
      · simp [hk]
    simp_rw [hstep]
    refine (Finset.sum_of_injOn (fun k => if hk : k ≤ n then (⟨k, by omega⟩ : Fin (n + 1)) else 0)
      ?_ ?_ ?_ ?_).symm
    · intro a ha b hb hab
      have ha' : a ≤ n := le_trans (mem_Icc.mp ha).2 hmn
      have hb' : b ≤ n := le_trans (mem_Icc.mp hb).2 hmn
      simp only [dite_eq_left ha', dite_eq_left hb'] at hab
      exact congrArg Fin.val hab
    · intro k _; exact mem_univ _
    · intro k _ hk_miss
      by_cases hk2 : 2 ≤ k.val
      · simp only [hk2, ite_true]
        have hgt : m.val < k.val := by
          by_contra hle; push Not at hle
          apply hk_miss
          refine ⟨k.val, mem_Icc.mpr ⟨hk2, hle⟩, ?_⟩
          simp [Nat.lt_succ_iff.mp k.isLt]
        have hL0 : blockCountingLeftEigen n m k = 0 := by
          change (if m.val = 0 then (if k.val = 0 then 1 else 0) else
            if k.val ≤ m.val then _ else 0) = 0
          simp [show m.val ≠ 0 by omega, show ¬ k.val ≤ m.val by omega]
        rw [hL0, mul_zero, mul_zero]
      · simp [hk2]
    · intro k hk
      obtain ⟨hk2, hkm⟩ := mem_Icc.mp hk
      have hkn : k ≤ n := le_trans hkm hmn
      simp only [dite_eq_left hkn, fL, hk2, ite_true]
      ring
  rw [h1]
  have hR_nn : 0 ≤ blockCountingRightEigen n (Fin.last n) m := by
    change 0 ≤ ((n.descFactorial m.val : ℕ) : ℝ) / ((n.ascFactorial m.val : ℕ) : ℝ)
    positivity
  apply mul_nonneg hR_nn
  have hsum1 : ∑ k ∈ Icc 1 m.val, (k : ℝ) * fL k = 2 * (m.val : ℝ) - 1 := by
    simpa only [fL, Fin.eta] using sum_mul_leftEigen_eq hm hmn
  have hsplit : ∑ k ∈ Icc 1 m.val, (k : ℝ) * fL k =
      1 * fL 1 + ∑ k ∈ Icc 2 m.val, (k : ℝ) * fL k := by
    have hIcc : Icc 1 m.val = insert 1 (Icc 2 m.val) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, sum_insert (by simp)]
    simp
  have hL1 : fL 1 = (2 * (m.val : ℝ) - 1) * (-1) ^ (m.val - 1) := by
    simp only [fL, dite_eq_left (show 1 ≤ n by omega)]
    change (if m.val = 0 then (if 1 = 0 then 1 else 0) else
      if 1 ≤ m.val then (2 * (m.val : ℝ) - 1) * (-1) ^ (m.val - 1) *
        (((1 : ℕ).ascFactorial (m.val - 1) : ℕ) : ℝ) /
        (((1 : ℕ).factorial : ℝ) * (((m.val - 1).factorial : ℕ) : ℝ)) else 0) = _
    simp only [show m.val ≠ 0 by omega, ite_false, show 1 ≤ m.val by omega, ite_true,
      Nat.factorial_one, Nat.cast_one, one_mul]
    have hasc : (1 : ℕ).ascFactorial (m.val - 1) = (m.val - 1).factorial := by simp
    rw [hasc]
    have hf0 : (((m.val - 1).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hf0]
  have hsum2 : ∑ k ∈ Icc 2 m.val, (k : ℝ) * fL k =
      (2 * (m.val : ℝ) - 1) * (1 - (-1) ^ (m.val - 1)) := by
    linarith [hsum1, hsplit, hL1]
  rw [hsum2]
  have h2m : (0 : ℝ) ≤ 2 * (m.val : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m.val := by exact_mod_cast hm
    linarith
  have hsign : (0 : ℝ) ≤ 1 - (-1 : ℝ) ^ (m.val - 1) := by
    rcases Nat.even_or_odd (m.val - 1) with ⟨r, hr⟩ | ⟨r, hr⟩
    · rw [hr, ← two_mul, Even.neg_one_pow ⟨r, by ring⟩]; norm_num
    · rw [hr, Odd.neg_one_pow ⟨r, rfl⟩]; norm_num
  exact mul_nonneg h2m hsign

private lemma bottleneck_epsilon_pos {I J : ℕ} (F : BottleneckFamily I J) : 0 < F.epsilon :=
  F.size_pos (I - 1) (by have := F.recent_pos; omega)

private lemma bottleneck_duration_pos {I J : ℕ} (F : BottleneckFamily I J) : 0 < F.duration := by
  unfold BottleneckFamily.duration
  have hI := F.recent_pos
  have hJ := F.older_pos
  have hlt := F.start_lt (I - 1) (by omega)
  have he : I - 1 + 1 = I := by omega
  rw [he] at hlt
  linarith

private lemma bottleneck_epsilon_le_sizeFn {I J : ℕ} (F : BottleneckFamily I J)
    (x : Fin J → Bool) {t : ℝ} (ht : 0 ≤ t) :
    F.epsilon ≤ (F.history x).sizeFn t := by
  have hK : 0 < I + J := by have := F.recent_pos; omega
  obtain ⟨j, hj, hstart, hstop⟩ := (F.history x).exists_piece hK ht
  rw [(F.history x).sizeFn_eq hj hstart hstop]
  simp only [BottleneckFamily.history]
  split_ifs with hjI
  · exact F.smallest j hjI
  · have := F.above
    have hmul : 0 ≤ (BottleneckFamily.jumpsThrough x (j - I) : ℝ) * F.delta :=
      mul_nonneg (Nat.cast_nonneg _) F.delta_pos.le
    unfold BottleneckFamily.epsilon
    linarith

/-- Equation (16) and the denominator estimate in the proof of Theorem 3: for any members
`x, y` of the family and every `n ≥ 2`, with `Lₙ = totalLength` and `H_{n-1} = tajimaA1 n`,
`Lₙ(y) − Lₙ(x) ≤ 2 J δ exp(−τ_B/ε) H_{n-1}` and `Lₙ(x) ≥ 2 ε H_{n-1}`. The same harmonic factor
appears in both bounds. The source fixes equal durations for the older epochs (§3.2); the first
inequality for an arbitrary increasing grid is derived here. -/
theorem bottleneck_length_bounds {I J : ℕ} (F : BottleneckFamily I J) (x y : Fin J → Bool)
    {n : ℕ} (hn : 2 ≤ n) :
    totalLength (F.history y).sizeFn n - totalLength (F.history x).sizeFn n ≤
      (J * F.delta * Real.exp (-F.duration / F.epsilon)) * (2 * tajimaA1 n) ∧
    2 * F.epsilon * tajimaA1 n ≤ totalLength (F.history x).sizeFn n := by
  have hK : 0 < I + J := by have := F.recent_pos; omega
  have hx_adm : Admissible (F.history x).sizeFn := admissible_sizeFn (F.history x) hK
  have hy_adm : Admissible (F.history y).sizeFn := admissible_sizeFn (F.history y) hK
  have heps : 0 < F.epsilon := bottleneck_epsilon_pos F
  have hdur : 0 < F.duration := bottleneck_duration_pos F
  have hdel : 0 < F.delta := F.delta_pos
  constructor
  · have hx_rep := (classLength_representation hx_adm hn).2.1
    have hy_rep := (classLength_representation hy_adm hn).2.1
    have h1_rep := (classLength_representation (admissible_const one_pos) hn).2.1
    have h1_const := (constant_lengths one_pos hn).2
    have hsum_V : pairSum n (fun m => ((m.choose 2 : ℕ) : ℝ)⁻¹) (treeWeight n) =
        2 * tajimaA1 n := by
      have hcm : ∀ m : ℕ, 2 ≤ m →
          firstCoalMean (fun _ => (1 : ℝ)) m = ((m.choose 2 : ℕ) : ℝ)⁻¹ := by
        intro m hm
        rw [firstCoalMean_eq_integral]
        have hcum1 : ∀ t : ℝ, cumRate (fun _ => (1 : ℝ)) t = t := fun t => by simp [cumRate]
        simp_rw [hcum1]
        have ha : 0 < ((m.choose 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm)
        rw [integral_exp_mul_Ioi (neg_lt_zero.mpr ha) 0]
        simp
      rw [show 2 * tajimaA1 n = totalLength (fun _ => (1 : ℝ)) n by rw [h1_const]; ring, h1_rep]
      unfold pairSum
      refine sum_congr rfl fun m _ => ?_
      by_cases hm : 2 ≤ m.val
      · simp [hm, hcm m.val hm]
      · simp [hm]
    rw [hy_rep, hx_rep, ← hsum_V]
    unfold pairSum
    rw [← sum_sub_distrib, mul_sum]
    refine sum_le_sum fun m _ => ?_
    by_cases hm : 2 ≤ m.val
    · simp only [hm, ite_true, ← sub_mul]
      have hV := treeWeight_nonneg hn hm
      have hlem2 := F.abs_firstCoalMean_sub_le y x hm
      have hexp : Real.exp (-(m.val.choose 2 : ℝ) * F.duration / F.epsilon) ≤
          Real.exp (-F.duration / F.epsilon) := by
        apply Real.exp_le_exp.mpr
        have ha : (1 : ℝ) ≤ (m.val.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hm
        have hde : 0 < F.duration / F.epsilon := div_pos hdur heps
        rw [show -(m.val.choose 2 : ℝ) * F.duration / F.epsilon =
            -(m.val.choose 2 : ℝ) * (F.duration / F.epsilon) by ring,
          show -F.duration / F.epsilon = -(F.duration / F.epsilon) by ring]
        nlinarith
      have hdiff_le : firstCoalMean (F.history y).sizeFn m.val -
          firstCoalMean (F.history x).sizeFn m.val ≤
          (J * F.delta * Real.exp (-F.duration / F.epsilon)) * ((m.val.choose 2 : ℕ) : ℝ)⁻¹ := by
        calc firstCoalMean (F.history y).sizeFn m.val -
                firstCoalMean (F.history x).sizeFn m.val
            ≤ |firstCoalMean (F.history y).sizeFn m.val -
                firstCoalMean (F.history x).sizeFn m.val| := le_abs_self _
          _ ≤ J * (F.delta / (m.val.choose 2 : ℝ)) *
                Real.exp (-(m.val.choose 2 : ℝ) * F.duration / F.epsilon) := hlem2
          _ ≤ J * (F.delta / (m.val.choose 2 : ℝ)) * Real.exp (-F.duration / F.epsilon) := by
              apply mul_le_mul_of_nonneg_left hexp
              positivity
          _ = (J * F.delta * Real.exp (-F.duration / F.epsilon)) *
                ((m.val.choose 2 : ℕ) : ℝ)⁻¹ := by ring
      calc (firstCoalMean (F.history y).sizeFn m.val - firstCoalMean (F.history x).sizeFn m.val) *
              treeWeight n m
          ≤ ((J * F.delta * Real.exp (-F.duration / F.epsilon)) *
              ((m.val.choose 2 : ℕ) : ℝ)⁻¹) * treeWeight n m :=
            mul_le_mul_of_nonneg_right hdiff_le hV
        _ = (J * F.delta * Real.exp (-F.duration / F.epsilon)) *
              (((m.val.choose 2 : ℕ) : ℝ)⁻¹ * treeWeight n m) := by ring
    · simp [hm]
  · have heps_adm := admissible_const heps
    rw [← (constant_lengths heps hn).2,
      (classLength_representation heps_adm hn).2.2,
      (classLength_representation hx_adm hn).2.2]
    refine sum_le_sum fun k hk => ?_
    obtain ⟨hk2, hkn⟩ := mem_Icc.mp hk
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg k)
    exact epochMean_le_of_cut heps_adm hx_adm hk2 hkn le_rfl
      (by intro t ht; exfalso; linarith [ht.1, ht.2])
      (by simp [cumRate])
      (fun _ _ u hu => bottleneck_epsilon_le_sizeFn F x hu.le)

/-! ### Theorem 6: KL divergence bound for bottleneck families -/

private lemma cumRate_update_point {η : ℝ → ℝ} (c v t : ℝ) :
    cumRate (Function.update η c v) t = cumRate η t := by
  unfold cumRate
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ s ∂volume, s ≠ c := by
    rw [ae_iff]; simp
  filter_upwards [hne] with s hs _
  simp [Function.update_of_ne hs]

private lemma admissible_update_point {η : ℝ → ℝ} (hη : Admissible η) {c v : ℝ} (hv : 0 < v) :
    Admissible (Function.update η c v) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    by_cases htc : t = c
    · subst htc; simpa using hv
    · simp [Function.update_of_ne htc, hη.pos t ht]
  · intro t ht
    refine (hη.localRate t ht).congr_ae ?_
    have hne : ∀ᵐ s ∂volume, s ≠ c := by rw [ae_iff]; simp
    filter_upwards [hne.filter_mono ae_restrict_le] with s hs
    simp [Function.update_of_ne hs]
  · simp_rw [cumRate_update_point]
    exact hη.pairSurvival

/-- Theorem 3, equation (12): if every size of member `x` at times `t ≥ start I` is at most
every size of member `y` at times `u ≥ start I`, the cut included, then for every `n ≥ 2`,
`D(qˣ ‖ qʸ) ≤ J (δ/ε) exp(−τ_B/ε)`, with `D = siteDivergence` from the one-site law of `x` to
that of `y`, `ε` the bottleneck size and `τ_B` its duration. The bound does not depend on `n`.
The source fixes equal durations for the older epochs (§3.2); the bound for an arbitrary
increasing grid is derived here. -/
theorem klDiv_siteLaw_bottleneck_le {I J : ℕ} (F : BottleneckFamily I J)
    (x y : Fin J → Bool)
    (htail : ∀ t ≥ F.start I, ∀ u ≥ F.start I, (F.history x).sizeFn t ≤ (F.history y).sizeFn u) :
    ∀ n : ℕ, 2 ≤ n →
      siteDivergence (F.history x).sizeFn (F.history y).sizeFn n ≤
        ((J * (F.delta / F.epsilon) * Real.exp (-F.duration / F.epsilon) : ℝ) : EReal) := by
  intro n hn
  have hI := F.recent_pos
  have hJ := F.older_pos
  have hK : 0 < I + J := by omega
  have heps : 0 < F.epsilon := bottleneck_epsilon_pos F
  have hdel : 0 < F.delta := F.delta_pos
  have hx_adm : Admissible (F.history x).sizeFn := admissible_sizeFn (F.history x) hK
  have hy_adm : Admissible (F.history y).sizeFn := admissible_sizeFn (F.history y) hK
  let η' : ℝ → ℝ := Function.update (F.history x).sizeFn (F.start I) F.epsilon
  let ζ' : ℝ → ℝ := Function.update (F.history y).sizeFn (F.start I) F.epsilon
  have hη'_adm : Admissible η' := admissible_update_point hx_adm heps
  have hζ'_adm : Admissible ζ' := admissible_update_point hy_adm heps
  have hcum_x : cumRate η' = cumRate (F.history x).sizeFn :=
    funext fun t => cumRate_update_point _ _ t
  have hcum_y : cumRate ζ' = cumRate (F.history y).sizeFn :=
    funext fun t => cumRate_update_point _ _ t
  have hsm_x : siteMass η' n = siteMass (F.history x).sizeFn n := by
    funext b; simp only [siteMass, totalLength, classLength, variableSFS, epochMean, hcum_x]
  have hsm_y : siteMass ζ' n = siteMass (F.history y).sizeFn n := by
    funext b; simp only [siteMass, totalLength, classLength, variableSFS, epochMean, hcum_y]
  have hfc_x : firstCoalMean η' = firstCoalMean (F.history x).sizeFn := by
    funext m; simp only [firstCoalMean_eq_integral, hcum_x]
  have hfc_y : firstCoalMean ζ' = firstCoalMean (F.history y).sizeFn := by
    funext m; simp only [firstCoalMean_eq_integral, hcum_y]
  have hdiv_eq : siteDivergence η' ζ' n =
      siteDivergence (F.history x).sizeFn (F.history y).sizeFn n := by
    simp only [siteDivergence, siteLaw, hsm_x, hsm_y]
  have hrel_eq : relativeFirstWaitLength η' ζ' n =
      relativeFirstWaitLength (F.history x).sizeFn (F.history y).sizeFn n := by
    simp only [relativeFirstWaitLength, hfc_x, hfc_y, totalLength, classLength, variableSFS,
      epochMean, hcum_x]
  have hpre : Set.EqOn η' ζ' (Set.Icc 0 (F.start I)) := by
    intro t ht
    by_cases hteq : t = F.start I
    · subst hteq; simp [η', ζ']
    · have hlt : t < F.start I := lt_of_le_of_ne ht.2 hteq
      simp only [η', ζ', Function.update_of_ne hteq]
      obtain ⟨j, hj, hstart, hstop⟩ := (F.history x).exists_piece hK ht.1
      have hjI : j < I := by
        by_contra hge; push Not at hge
        have hle := (F.history x).start_mono hge hj
        change F.start I ≤ F.start j at hle
        change F.start j ≤ t at hstart
        linarith
      rw [(F.history x).sizeFn_eq hj hstart hstop,
        (F.history y).sizeFn_eq hj hstart hstop]
      simp [BottleneckFamily.history, hjI]
  have htail' : ∀ t > F.start I, ∀ u > F.start I, η' t ≤ ζ' u := by
    intro t ht u hu
    simp only [η', ζ', Function.update_of_ne (ne_of_gt ht), Function.update_of_ne (ne_of_gt hu)]
    exact htail t ht.le u hu.le
  have hcut_nn : 0 ≤ F.start I := (F.history x).start_nonneg (by omega)
  have h1 := klDiv_siteLaw_le_relativeLength hη'_adm hζ'_adm hn hcut_nn hpre htail'
  rw [hdiv_eq, hrel_eq] at h1
  refine le_trans h1 (EReal.coe_le_coe_iff.mpr ?_)
  have hrel : relativeFirstWaitLength (F.history x).sizeFn (F.history y).sizeFn n =
      (totalLength (F.history y).sizeFn n - totalLength (F.history x).sizeFn n) /
        totalLength (F.history x).sizeFn n := by
    unfold relativeFirstWaitLength
    congr 1
    rw [(classLength_representation hy_adm hn).2.1, (classLength_representation hx_adm hn).2.1]
    unfold pairSum
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun m _ => ?_
    by_cases hm : 2 ≤ m.val <;> simp [hm, sub_mul]
  rw [hrel]
  obtain ⟨hnum, hden⟩ := bottleneck_length_bounds F x y hn
  have hA1_pos : 0 < tajimaA1 n := by
    unfold tajimaA1
    exact sum_pos (fun i hi => inv_pos.mpr (Nat.cast_pos.mpr (mem_Ico.mp hi).1))
      ⟨1, mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  have h2eA1 : 0 < 2 * F.epsilon * tajimaA1 n := by positivity
  have hLx_pos : 0 < totalLength (F.history x).sizeFn n := lt_of_lt_of_le h2eA1 hden
  have hnum_nn : 0 ≤ (J * F.delta * Real.exp (-F.duration / F.epsilon)) * (2 * tajimaA1 n) := by
    positivity
  calc (totalLength (F.history y).sizeFn n - totalLength (F.history x).sizeFn n) /
        totalLength (F.history x).sizeFn n
      ≤ ((J * F.delta * Real.exp (-F.duration / F.epsilon)) * (2 * tajimaA1 n)) /
          totalLength (F.history x).sizeFn n :=
        div_le_div_of_nonneg_right hnum hLx_pos.le
    _ ≤ ((J * F.delta * Real.exp (-F.duration / F.epsilon)) * (2 * tajimaA1 n)) /
          (2 * F.epsilon * tajimaA1 n) :=
        div_le_div_of_nonneg_left hnum_nn h2eA1 hden
    _ = J * (F.delta / F.epsilon) * Real.exp (-F.duration / F.epsilon) := by
        field_simp [heps.ne', hA1_pos.ne']

end WantedExt.Biology.PopulationGenetics.Coalescent.SFSDivergenceWanted
