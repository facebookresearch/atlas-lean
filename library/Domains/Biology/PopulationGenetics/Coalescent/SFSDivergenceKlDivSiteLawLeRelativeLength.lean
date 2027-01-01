/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.SFSDivergence
public import Mathlib.InformationTheory.KullbackLeibler.Basic
import Domains.Biology.PopulationGenetics.MultispeciesCoalescent
import Domains.Biology.PopulationGenetics.Coalescent.SFSGrowth
import MathlibExt.InformationTheory.FiniteEntropy
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Comparing frequency laws through their coalescent clocks

`klDiv_siteLaw_le_relativeLength` bounds the directed divergence of the normalized
site-frequency laws by the relative increase in total expected branch length. The histories
are admissible, agree through a nonnegative cutoff, and their sizes are ordered at every pair
of times beyond that cutoff; the sample has at least two leaves.

For `klDiv_siteLaw_le_relativeLength`, a contraction matches the coalescent clocks and
compares occupation integrals. Expressing total lengths in the first-wait basis and applying
a finite-law logarithmic bound gives the inequality in the extended reals.

Source: J. Terhorst and Y. S. Song, arXiv:1505.04228v1, §3.1, Theorem 1, equation (6).
-/

@[expose] public noncomputable section

open MeasureTheory Finset InformationTheory Set Filter Topology
open MathlibExt.Biology.PopulationGenetics.Coalescent
open VariableSFS KingmanBlockCounting
open Domains.Biology.PopulationGenetics.Coalescent.SFSClassLength
open Domains.Biology.PopulationGenetics.Coalescent.SFSDivergence

namespace WantedExt.Biology.PopulationGenetics.Coalescent.SFSDivergenceWanted

private lemma rate_interval {η : ℝ → ℝ} (hη : Admissible η) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun t => (η t)⁻¹) volume a b :=
  (hη.localRate a ha).symm.trans (hη.localRate b hb)

private lemma clock_sub {η : ℝ → ℝ} (hη : Admissible η) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    cumRate η b - cumRate η a = ∫ t in a..b, (η t)⁻¹ := by
  change (∫ t in 0..b, (η t)⁻¹) - (∫ t in 0..a, (η t)⁻¹) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hη.localRate a ha)
    (rate_interval hη ha hb)]
  ring

private lemma clock_strictMono {η : ℝ → ℝ} (hη : Admissible η) :
    StrictMonoOn (cumRate η) (Ici 0) := by
  intro a ha b hb hab
  rw [← sub_pos, clock_sub hη ha hb]
  exact intervalIntegral.intervalIntegral_pos_of_pos_on (rate_interval hη ha hb)
    (fun t ht => inv_pos.mpr (hη.pos t (ha.trans ht.1.le))) hab

private lemma clock_nonneg {η : ℝ → ℝ} (hη : Admissible η) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ cumRate η t := by
  simpa [cumRate] using (clock_strictMono hη).monotoneOn (show 0 ∈ Ici (0 : ℝ) from le_rfl)
    ht ht

private lemma clock_continuous {η : ℝ → ℝ} (hη : Admissible η) {T : ℝ}
    (hT : 0 ≤ T) : ContinuousOn (cumRate η) (Icc 0 T) := by
  change ContinuousOn (fun t => ∫ s in 0..t, (η s)⁻¹) (Icc 0 T)
  simpa only [uIcc_of_le hT] using
    intervalIntegral.continuousOn_primitive_interval' (hη.localRate T hT)
      (show (0 : ℝ) ∈ uIcc 0 T from left_mem_uIcc)

private lemma clock_surj {η : ℝ → ℝ} (hη : Admissible η) :
    SurjOn (cumRate η) (Ici 0) (Ici 0) := by
  intro y hy
  have hunbounded : ∃ T : ℝ, 0 ≤ T ∧ y ≤ cumRate η T := by
    by_contra! h
    have hi : Integrable (fun _ : ℝ => Real.exp (-y)) (volume.restrict (Ioi 0)) := by
      apply hη.pairSurvival.mono' continuous_const.aestronglyMeasurable
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (neg_le_neg (h t ht.le).le)
    have hf := (integrable_const_iff_isFiniteMeasure (Real.exp_ne_zero (-y))).mp hi
    have : (volume.restrict (Ioi (0 : ℝ))) univ < ⊤ := hf.measure_univ_lt_top
    simp at this
  obtain ⟨T, hT, hyT⟩ := hunbounded
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc hT (clock_continuous hη hT)
    (show y ∈ Icc (cumRate η 0) (cumRate η T) by simpa [cumRate] using And.intro hy hyT)
  exact ⟨t, ht.1, he⟩

private lemma clock_pre {η ζ : ℝ → ℝ} {cut : ℝ}
    (hpre : EqOn η ζ (Icc 0 cut)) {t : ℝ} (ht : t ∈ Icc 0 cut) :
    cumRate η t = cumRate ζ t := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht.1]
  intro s hs
  change (η s)⁻¹ = (ζ s)⁻¹
  rw [hpre ⟨hs.1, hs.2.trans ht.2⟩]

private lemma tail_separator {η ζ : ℝ → ℝ} (hη : Admissible η) {cut : ℝ}
    (hc : 0 ≤ cut) (htail : ∀ t > cut, ∀ u > cut, η t ≤ ζ u) :
    ∃ C : ℝ, 0 < C ∧ (∀ t > cut, η t ≤ C) ∧ (∀ t > cut, C ≤ ζ t) := by
  let S := η '' Ioi cut
  have hb : BddAbove S := ⟨ζ (cut + 1), by
    rintro _ ⟨t, ht, rfl⟩
    exact htail t ht _ (by linarith)⟩
  have hmem : η (cut + 1) ∈ S := ⟨cut + 1, by simp, rfl⟩
  refine ⟨sSup S, (hη.pos _ (by linarith)).trans_le (le_csSup hb hmem), ?_, ?_⟩
  · intro t ht
    exact le_csSup hb ⟨t, ht, rfl⟩
  · intro t ht
    apply csSup_le ⟨_, hmem⟩
    rintro _ ⟨u, hu, rfl⟩
    exact htail u hu t ht

private lemma time_contraction {η ζ : ℝ → ℝ} (hη : Admissible η) (hζ : Admissible ζ)
    {cut : ℝ} (hc : 0 ≤ cut) (hpre : EqOn η ζ (Icc 0 cut))
    (htail : ∀ t > cut, ∀ u > cut, η t ≤ ζ u) :
    ∃ g : ℝ → ℝ, LipschitzOnWith 1 g (Ici 0) ∧ BijOn g (Ioi 0) (Ioi 0) ∧
      ∀ t ∈ Set.Ici (0 : ℝ), cumRate η (g t) = cumRate ζ t := by
  classical
  let g := fun t => Function.invFunOn (cumRate η) (Ici 0) (cumRate ζ t)
  have hg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ g t ∧ cumRate η (g t) = cumRate ζ t :=
    Function.invFunOn_pos (clock_surj hη (clock_nonneg hζ ht))
  have hm : StrictMonoOn g (Ici 0) := by
    intro s hs t ht hst
    exact ((clock_strictMono hη).lt_iff_lt (hg s hs).1 (hg t ht).1).mp
      (by rw [(hg s hs).2, (hg t ht).2]; exact clock_strictMono hζ hs ht hst)
  have hfix (t : ℝ) (ht : t ∈ Icc 0 cut) : g t = t := by
    apply (clock_strictMono hη).injOn (hg t ht.1).1 ht.1
    rw [(hg t ht.1).2, clock_pre hpre ht]
  have hz : g 0 = 0 := hfix 0 ⟨le_rfl, hc⟩
  have hcut : g cut = cut := hfix cut ⟨hc, le_rfl⟩
  have hpos (t : ℝ) (ht : 0 < t) : 0 < g t := by
    simpa only [hz] using hm (show 0 ∈ Ici (0 : ℝ) from le_rfl) ht.le ht
  obtain ⟨C, hC, hηC, hCζ⟩ := tail_separator hη hc htail
  have tail_bound (s t : ℝ) (hs : cut ≤ s) (hst : s ≤ t) : g t - g s ≤ t - s := by
    have hs0 := hc.trans hs
    have ht0 := hs0.trans hst
    have hgs : cut ≤ g s := by
      simpa only [hcut] using hm.monotoneOn hc hs0 hs
    have hgt : g s ≤ g t := hm.monotoneOn hs0 ht0 hst
    have h₁ : (g t - g s) * C⁻¹ ≤ cumRate η (g t) - cumRate η (g s) := by
      rw [clock_sub hη (hg s hs0).1 (hg t ht0).1]
      calc
        _ = ∫ _ in g s..g t, C⁻¹ := by simp
        _ ≤ _ := intervalIntegral.integral_mono_on_of_le_Ioo hgt
          intervalIntegrable_const (rate_interval hη (hg s hs0).1 (hg t ht0).1)
          (fun u hu => inv_le_inv₀ hC (hη.pos u (hc.trans (hgs.trans hu.1.le)))
            |>.mpr (hηC u (hgs.trans_lt hu.1)))
    have h₂ : cumRate ζ t - cumRate ζ s ≤ (t - s) * C⁻¹ := by
      rw [clock_sub hζ hs0 ht0]
      calc
        _ ≤ ∫ _ in s..t, C⁻¹ := intervalIntegral.integral_mono_on_of_le_Ioo hst
          (rate_interval hζ hs0 ht0) intervalIntegrable_const
          (fun u hu => inv_le_inv₀ (hζ.pos u (hs0.trans hu.1.le)) hC
            |>.mpr (hCζ u (hs.trans_lt hu.1)))
        _ = _ := by simp
    rw [(hg t ht0).2, (hg s hs0).2] at h₁
    exact (mul_le_mul_iff_left₀ (inv_pos.mpr hC)).mp (h₁.trans h₂)
  have hbound (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) : g t - g s ≤ t - s := by
    by_cases htc : t ≤ cut
    · rw [hfix s ⟨hs, hst.trans htc⟩, hfix t ⟨hs.trans hst, htc⟩]
    by_cases hsc : cut ≤ s
    · exact tail_bound s t hsc hst
    · have h := tail_bound cut t le_rfl (le_of_not_ge htc)
      rw [hcut] at h
      rw [hfix s ⟨hs, (le_of_not_ge hsc)⟩]
      linarith
  refine ⟨g, ?_, ?_, fun t ht => (hg t ht).2⟩
  · apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    rcases le_total s t with hst | hts
    · rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hm.monotoneOn hs ht hst)),
        Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hst)]
      simpa using hbound s t hs hst
    · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hm.monotoneOn ht hs hts)),
        Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hts)]
      simpa using hbound t s ht hts
  · refine ⟨fun t ht => hpos t ht, hm.injOn.mono Ioi_subset_Ici_self, ?_⟩
    intro u hu
    obtain ⟨t, ht, he⟩ := clock_surj hζ (clock_nonneg hη hu.le)
    have hgu : g t = u := (clock_strictMono hη).injOn (hg t ht).1 hu.le
      ((hg t ht).2.trans he)
    refine ⟨t, ?_, hgu⟩
    change 0 < t
    by_contra! ht0
    have : t = 0 := le_antisymm ht0 ht
    rw [this, hz] at hgu
    exact hu.ne' hgu.symm

private lemma measurable_clock {η : ℝ → ℝ} (hη : Admissible η) :
    Measurable (fun t => cumRate η (max t 0)) := by
  apply Monotone.measurable
  intro s t hst
  exact (clock_strictMono hη).monotoneOn (le_max_right _ _) (le_max_right _ _)
    (max_le_max_right _ hst)

private lemma integral_clock_le {η ζ : ℝ → ℝ} (hη : Admissible η) (hζ : Admissible ζ)
    {cut : ℝ} (hc : 0 ≤ cut) (hpre : EqOn η ζ (Icc 0 cut))
    (htail : ∀ t > cut, ∀ u > cut, η t ≤ ζ u) {f : ℝ → ℝ}
    (hf : Continuous f) (hfpos : ∀ t, 0 ≤ t → 0 ≤ f t)
    (hfi : IntegrableOn (fun t => f (cumRate ζ t)) (Ioi 0)) :
    (∫ t in Ioi (0 : ℝ), f (cumRate η t)) ≤ ∫ t in Ioi (0 : ℝ), f (cumRate ζ t) := by
  obtain ⟨g, hgl, hgb, hgc⟩ := time_contraction hη hζ hc hpre htail
  let μ := volume.restrict (Ioi (0 : ℝ))
  have hgm : AEMeasurable g μ :=
    (hgl.continuousOn.mono Ioi_subset_Ici_self).aemeasurable measurableSet_Ioi
  have hle : μ ≤ Measure.map g μ := by
    apply Measure.le_iff.mpr
    intro s hs
    rw [Measure.map_apply_of_aemeasurable hgm hs]
    change volume.restrict (Ioi (0 : ℝ)) s ≤ volume.restrict (Ioi (0 : ℝ)) (g ⁻¹' s)
    rw [Measure.restrict_apply' measurableSet_Ioi,
      Measure.restrict_apply' measurableSet_Ioi]
    have he : g '' (g ⁻¹' s ∩ Ioi 0) = s ∩ Ioi 0 := by
      ext x
      constructor
      · rintro ⟨t, ⟨hts, ht⟩, rfl⟩
        exact ⟨hts, hgb.mapsTo ht⟩
      · rintro ⟨hxs, hx⟩
        obtain ⟨t, ht, rfl⟩ := hgb.surjOn hx
        exact ⟨t, ⟨hxs, ht⟩, rfl⟩
    have hl := (hgl.mono (show g ⁻¹' s ∩ Ioi 0 ⊆ Ici 0 from
      fun _ h => h.2.le)).hausdorffMeasure_image_le (d := 1) (by norm_num)
    simpa only [he, hausdorffMeasure_real, ENNReal.coe_one,
      ENNReal.one_rpow, one_mul] using hl
  let F := fun t => f (cumRate η (max t 0))
  have hFm : Measurable F := hf.measurable.comp (measurable_clock hη)
  have he : (fun t => F (g t)) =ᵐ[μ] fun t => f (cumRate ζ t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp only [F, max_eq_left (hgb.mapsTo ht).le, hgc t ht.le]
  have hFi : Integrable F (Measure.map g μ) :=
    (integrable_map_measure hFm.aestronglyMeasurable hgm).mpr (hfi.congr he.symm)
  have hi := integral_mono_measure hle (Filter.Eventually.of_forall (fun t =>
    hfpos _ (clock_nonneg hη (le_max_right t 0)))) hFi
  rw [integral_map hgm hFm.aestronglyMeasurable, integral_congr_ae he] at hi
  convert hi using 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simp only [max_eq_left ht.le]

private lemma survival_integrable {η : ℝ → ℝ} (hη : Admissible η) {m : ℕ}
    (hm : 2 ≤ m) :
    IntegrableOn (fun t => Real.exp (-(m.choose 2 : ℝ) * cumRate η t)) (Ioi 0) := by
  have hc : (1 : ℝ) ≤ m.choose 2 := by
    exact_mod_cast Nat.choose_pos hm
  have hmbl : AEStronglyMeasurable
      (fun t => Real.exp (-(m.choose 2 : ℝ) * cumRate η t))
      (volume.restrict (Ioi 0)) := by
    apply (Real.measurable_exp.comp
      ((measurable_clock hη).const_mul (-(m.choose 2 : ℝ)))).aestronglyMeasurable.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp only [Function.comp_def, max_eq_left ht.le]
  apply hη.pairSurvival.mono' hmbl
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  nlinarith [clock_nonneg hη ht.le]

private lemma spectral_occupation (n : ℕ) (k : Fin (n + 1)) (hk : 2 ≤ k.val) (u : ℝ) :
    tavareProb n k u = ∑ m : Fin (n + 1), if 2 ≤ m.val then
      Real.exp (-(m.val.choose 2 : ℝ) * u) *
        (blockCountingRightEigen n (Fin.last n) m * blockCountingLeftEigen n m k) else 0 := by
  change tavareProb (Fin.last n) k u = _
  rw [← exp_blockCountingGenerator_apply n u (Fin.last n) k (by omega) (Fin.le_last _),
    exp_smul_blockCountingGenerator, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]
  apply sum_congr rfl
  intro m _
  by_cases hm : 2 ≤ m.val
  · simp only [hm, ite_true, blockCountingEigenvalue]
    rw [mul_comm u]
    ring
  · have hzero : blockCountingLeftEigen n m k = 0 := by
      have hk0 : k ≠ 0 := by
        simpa only [ne_eq, Fin.ext_iff, Fin.val_zero] using (show k.val ≠ 0 by omega)
      simp [blockCountingLeftEigen, hk0, show ¬ k ≤ m by omega]
    simp [hm, hzero]

private lemma occupation_integrable {η : ℝ → ℝ} (hη : Admissible η)
    {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    IntegrableOn (fun t => tavareProb n k (cumRate η t)) (Ioi 0) := by
  let j : Fin (n + 1) := ⟨k, by omega⟩
  simp_rw [show k = j.val from rfl, spectral_occupation n j hk]
  apply integrable_finsetSum
  intro m _
  by_cases hm : 2 ≤ m.val
  · simp only [hm, ite_true]
    exact (survival_integrable hη hm).mul_const _
  · simp only [hm, ite_false]
    exact integrable_zero _ _ _

private lemma occupation_firstWait {η : ℝ → ℝ} (hη : Admissible η)
    (n : ℕ) (k : Fin (n + 1)) (hk : 2 ≤ k.val) :
    epochMean η n k = ∑ m : Fin (n + 1), if 2 ≤ m.val then
      firstCoalMean η m *
        (blockCountingRightEigen n (Fin.last n) m * blockCountingLeftEigen n m k) else 0 := by
  unfold epochMean
  simp_rw [spectral_occupation n k hk]
  rw [integral_finsetSum]
  · apply sum_congr rfl
    intro m _
    by_cases hm : 2 ≤ m.val
    · simp only [hm, ite_true, integral_mul_const, firstCoalMean_eq_integral]
    · simp only [hm, ite_false, integral_zero]
  · intro m _
    by_cases hm : 2 ≤ m.val
    · simp only [hm, ite_true]
      exact (survival_integrable hη hm).mul_const _
    · simp only [hm, ite_false]
      exact integrable_zero _ _ _

private lemma sum_states (n : ℕ) (f : ℕ → ℝ) :
    (∑ k ∈ Icc 2 n, f k) = ∑ k : Fin (n + 1), if 2 ≤ k.val then f k else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => if 2 ≤ k then f k else 0), ← sum_filter]
  congr 1
  ext k
  simp only [Finset.mem_Icc, mem_filter, Finset.mem_range]
  omega

private lemma length_firstWait {η : ℝ → ℝ} (hη : Admissible η) (n b : ℕ) :
    classLength η n b = ∑ m : Fin (n + 1),
      if 2 ≤ m.val then firstCoalMean η m * classWeight n b m else 0 := by
  simp only [classLength, variableSFS, div_self (by norm_num : (2 : ℝ) ≠ 0), one_mul,
    sum_states]
  calc
    _ = ∑ k : Fin (n + 1), ∑ m : Fin (n + 1),
        if 2 ≤ k.val then if 2 ≤ m.val then
          sfsKernel n b k * (firstCoalMean η m *
            (blockCountingRightEigen n (Fin.last n) m * blockCountingLeftEigen n m k))
        else 0 else 0 := by
      apply sum_congr rfl
      intro k _
      by_cases hk : 2 ≤ k.val
      · simp only [hk, ite_true, occupation_firstWait hη n k hk, mul_sum, mul_ite, mul_zero]
      · simp [hk]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro m _
      by_cases hm : 2 ≤ m.val
      · simp only [hm, ite_true, classWeight, mul_sum]
        apply sum_congr rfl
        intro k _
        split_ifs <;> ring
      · simp [hm]

private lemma occupation_nonneg {η : ℝ → ℝ} (hη : Admissible η)
    {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) : 0 ≤ epochMean η n k := by
  apply setIntegral_nonneg measurableSet_Ioi
  intro t ht
  exact MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent.tavareProb_nonneg
    (Finset.mem_Icc.mpr ⟨by omega, hkn⟩) (clock_nonneg hη ht.le)

private lemma length_nonneg {η : ℝ → ℝ} (hη : Admissible η) (n b : ℕ) :
    0 ≤ classLength η n b := by
  simp only [classLength, variableSFS, div_self (by norm_num : (2 : ℝ) ≠ 0), one_mul]
  apply sum_nonneg
  intro k hk
  exact mul_nonneg (SFSGrowth.sfsKernel_nonneg _ _ _)
    (occupation_nonneg hη (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2)

private lemma total_pos {η : ℝ → ℝ} (hη : Admissible η) {n : ℕ} (hn : 2 ≤ n) :
    0 < totalLength η n := by
  have hepoch : 0 < epochMean η n n := by
    have hp (t : ℝ) : 0 < tavareProb n n (cumRate η t) := by
      have hfac (k : ℕ) : (0 : ℝ) < n.ascFactorial k := by
        have hf := Nat.ascFactorial_pos (n - 1) k
        rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hf
        exact_mod_cast hf
      have hdesc : (0 : ℝ) < n.descFactorial n := by
        exact_mod_cast Nat.descFactorial_pos.mpr (le_refl n)
      have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
      simp only [tavareProb, Finset.Icc_self, sum_singleton, Nat.sub_self, pow_zero, mul_one]
      exact div_pos (mul_pos (mul_pos (mul_pos (Real.exp_pos _) (by linarith))
        (hfac _)) hdesc) (mul_pos
          (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos n))
            (Nat.cast_pos.mpr (Nat.factorial_pos 0))) (hfac n))
    apply (integral_pos_iff_support_of_nonneg (fun t => (hp t).le)
      (occupation_integrable hη hn le_rfl)).mpr
    simp [Function.support, (hp _).ne']
  have hsingle : 0 < classLength η n 1 := by
    have hk : 0 < sfsKernel n 1 n := by
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using
        sfsKernel_diag_pos (n := n) (i := 1) le_rfl (by omega)
    simp only [classLength, variableSFS, div_self (by norm_num : (2 : ℝ) ≠ 0), one_mul]
    apply sum_pos' (fun k hk => mul_nonneg (SFSGrowth.sfsKernel_nonneg _ _ _)
      (occupation_nonneg hη (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2))
    exact ⟨n, Finset.mem_Icc.mpr ⟨hn, le_rfl⟩, mul_pos hk hepoch⟩
  exact sum_pos' (fun b _ => length_nonneg hη n (b.val + 1))
    ⟨⟨0, by omega⟩, mem_univ _, hsingle⟩

private lemma length_mono {η ζ : ℝ → ℝ} (hη : Admissible η) (hζ : Admissible ζ)
    {cut : ℝ} (hc : 0 ≤ cut) (hpre : EqOn η ζ (Icc 0 cut))
    (htail : ∀ t > cut, ∀ u > cut, η t ≤ ζ u) (n b : ℕ) :
    classLength η n b ≤ classLength ζ n b := by
  simp only [classLength, variableSFS, div_self (by norm_num : (2 : ℝ) ≠ 0), one_mul]
  apply sum_le_sum
  intro k hk
  apply mul_le_mul_of_nonneg_left _ (SFSGrowth.sfsKernel_nonneg _ _ _)
  apply integral_clock_le hη hζ hc hpre htail
  · unfold tavareProb
    fun_prop
  · intro t ht
    exact MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent.tavareProb_nonneg
      (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hk).1; omega,
        (Finset.mem_Icc.mp hk).2⟩) ht
  · exact occupation_integrable hζ (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2

private lemma total_firstWait {η : ℝ → ℝ} (hη : Admissible η) (n : ℕ) :
    totalLength η n = pairSum n (firstCoalMean η) (treeWeight n) := by
  unfold totalLength pairSum treeWeight
  simp_rw [length_firstWait hη]
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  split_ifs <;> simp_all [mul_sum]

private lemma relative_eq {η ζ : ℝ → ℝ} (hη : Admissible η) (hζ : Admissible ζ) (n : ℕ) :
    relativeFirstWaitLength η ζ n = (totalLength ζ n - totalLength η n) / totalLength η n := by
  unfold relativeFirstWaitLength
  congr 1
  rw [total_firstWait hη, total_firstWait hζ]
  simp only [pairSum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro m _
  split_ifs <;> ring

private lemma kl_bound_of_lengths {η ζ : ℝ → ℝ} {n : ℕ}
    (hη : ∀ b : Fin (n - 1), 0 ≤ classLength η n (b.val + 1))
    (hP : 0 < totalLength η n)
    (hle : ∀ b : Fin (n - 1), classLength η n (b.val + 1) ≤ classLength ζ n (b.val + 1)) :
    siteDivergence η ζ n ≤ ((totalLength ζ n - totalLength η n) / totalLength η n : ℝ) := by
  have hPQ : totalLength η n ≤ totalLength ζ n := sum_le_sum fun b _ => hle b
  have hQ : 0 < totalLength ζ n := hP.trans_le hPQ
  have hp (b : Fin (n - 1)) : 0 ≤ siteMass η n b := div_nonneg (hη b) hP.le
  have hq (b : Fin (n - 1)) : 0 ≤ siteMass ζ n b := div_nonneg ((hη b).trans (hle b)) hQ.le
  let instSiteEta : IsProbabilityMeasure (siteLaw η n) :=
    MathlibExt.Probability.isProbabilityMeasure_weightLaw _ hp (sum_siteMass hP.ne')
  let instSiteZeta : IsProbabilityMeasure (siteLaw ζ n) :=
    MathlibExt.Probability.isProbabilityMeasure_weightLaw _ hq (sum_siteMass hQ.ne')
  have hC : 0 < totalLength ζ n / totalLength η n := div_pos hQ hP
  have hr (b : Fin (n - 1)) : siteMass η n b ≤
      (totalLength ζ n / totalLength η n) * siteMass ζ n b := by
    dsimp [siteMass]
    field_simp
    nlinarith [hle b]
  have hac : siteLaw η n ≪ siteLaw ζ n := by
    apply Measure.absolutelyContinuous_of_le_smul
      (c := ENNReal.ofReal (totalLength ζ n / totalLength η n))
    unfold siteLaw MathlibExt.Probability.weightLaw
    rw [Finset.smul_sum]
    apply sum_le_sum
    intro b _
    rw [smul_smul]
    apply Measure.le_iff.mpr
    intro s hs
    simp only [smul_apply, smul_eq_mul]
    rw [← ENNReal.ofReal_mul hC.le]
    exact mul_le_mul (ENNReal.ofReal_le_ofReal (hr b)) le_rfl bot_le bot_le
  have hfinite := klDiv_ne_top hac (Integrable.of_finite (f := llr (siteLaw η n) (siteLaw ζ n)))
  have hkl : (klDiv (siteLaw η n) (siteLaw ζ n)).toReal =
      ∑ b, siteMass η n b * Real.log (siteMass η n b / siteMass ζ n b) := by
    rw [toReal_klDiv_eq_sum hac (by simp)]
    apply sum_congr rfl
    intro b _
    rw [show (siteLaw η n).real {b} = siteMass η n b from
      MathlibExt.Probability.measureReal_weightLaw_singleton hp b,
      show (siteLaw ζ n).real {b} = siteMass ζ n b from
      MathlibExt.Probability.measureReal_weightLaw_singleton hq b]
  have hbound : (klDiv (siteLaw η n) (siteLaw ζ n)).toReal ≤
      (totalLength ζ n - totalLength η n) / totalLength η n := by
    calc
      _ = ∑ b, siteMass η n b * Real.log (siteMass η n b / siteMass ζ n b) := hkl
      _ ≤ ∑ b, siteMass η n b * Real.log (totalLength ζ n / totalLength η n) := by
        apply sum_le_sum
        intro b _
        rcases (hp b).eq_or_lt with hz | hpos
        · simp [← hz]
        · have hqpos : 0 < siteMass ζ n b := by
            by_contra! hnot
            have := hr b
            have hzero := le_antisymm hnot (hq b)
            rw [hzero, mul_zero] at this
            exact hpos.not_ge this
          apply mul_le_mul_of_nonneg_left _ (hp b)
          exact Real.log_le_log (div_pos hpos hqpos)
            ((div_le_iff₀ hqpos).mpr (hr b))
      _ = Real.log (totalLength ζ n / totalLength η n) := by
        rw [← sum_mul, sum_siteMass hP.ne', one_mul]
      _ ≤ totalLength ζ n / totalLength η n - 1 := Real.log_le_sub_one_of_pos hC
      _ = _ := by rw [sub_div, div_self hP.ne']
  unfold siteDivergence
  rw [← EReal.coe_ennreal_toReal hfinite]
  exact EReal.coe_le_coe_iff.mpr hbound

/-- Theorem 1, equation (6): let `η` and `ζ` be admissible histories that coincide on
`[0, cut]`, with `η(t) ≤ ζ(u)` for every pair `t, u > cut` (not merely at equal times). Then
for every `n ≥ 2`, `D(q^η ‖ q^ζ) ≤ ⟨c^ζ − c^η, Vₙ⟩ / Lₙ(η)`, where the right side is
`relativeFirstWaitLength η ζ n` and `D` is `siteDivergence`, taken from the first one-site
law to the second: the relative change of the first-wait total length. -/
public theorem klDiv_siteLaw_le_relativeLength {η ζ : ℝ → ℝ} (hη : Admissible η)
    (hζ : Admissible ζ) {n : ℕ} (hn : 2 ≤ n) {cut : ℝ} (hc : 0 ≤ cut)
    (hpre : Set.EqOn η ζ (Set.Icc 0 cut)) (htail : ∀ t > cut, ∀ u > cut, η t ≤ ζ u) :
    siteDivergence η ζ n ≤ (relativeFirstWaitLength η ζ n : EReal) := by
  rw [relative_eq hη hζ]
  exact kl_bound_of_lengths (fun b => length_nonneg hη n (b.val + 1)) (total_pos hη hn)
    (fun b => length_mono hη hζ hc hpre htail n (b.val + 1))

end WantedExt.Biology.PopulationGenetics.Coalescent.SFSDivergenceWanted
