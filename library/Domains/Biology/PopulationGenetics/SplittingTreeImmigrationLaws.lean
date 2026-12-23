/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.SplittingTreeImmigration
public import Domains.Biology.PopulationGenetics.SplittingTreeScale
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import MathlibExt.Probability.ProbabilityGeneratingFunction
public import MathlibExt.Probability.Process.PoissonProcess
public import MathlibExt.Probability.Independence.MarkedTerms

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw
import MathlibExt.MeasureTheory.Measure.LaplaceDeterminacy
import MathlibExt.Probability.Distributions.ExponentialMoments
import MathlibExt.Probability.Distributions.Gamma

/-!
# Negative binomial and Gamma laws of a CMJ population with immigration

Immigrants arrive at the points of a Poisson process and each founds an independent splitting tree
(`Domains.Biology.PopulationGenetics.SplittingTreeImmigration`). This file proves the laws of the
total population: its negative binomial law at a fixed time, in terms of the scale function of the
tree (`pgf_immTotal`), and, in the supercritical case, its almost sure Malthusian limit, a sum over
the surviving families with a Gamma law, together with the joint law of the limits and of the
immigration times of these families
(`WantedExt.Biology.CMJImmigrationLawsWanted.cmj_immigration_negbinom_gamma`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open Domains.Biology.PopulationGenetics.SplittingTree
open MathlibExt.Probability
open scoped ENNReal NNReal

namespace Domains.Biology.PopulationGenetics.SplittingTreeImmigration

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! ### The generating function of the total population -/

-- Negative binomial law of the total population: for Poisson immigration at rate `θ` of independent
-- splitting trees with birth rate `b` and scale function `W`, the total population at time `t` has
-- the generating function `(W(t)^{-1} / (1 - s (1 - W(t)^{-1})))^{θ / b}` on `[0, 1]`.
theorem pgf_immTotal (PV : Measure ℝ≥0∞) [IsProbabilityMeasure PV] (hPV0 : PV {0} = 0)
    {b θ ν : ℝ} (hb : 0 < b) (hθ : 0 < θ) (hν : 0 < ν) {T : ℕ → Ω → ℝ} {F : ℕ → Ω → Sample}
    (hT : ∀ i, HasLaw (T i) (expMeasure θ) P) (hTind : iIndepFun T P)
    (hF : ∀ i, HasLaw (F i) (measure PV hb hν) P) (hFind : iIndepFun F P)
    (hTF : IndepFun (fun ω i ↦ T i ω) (fun ω i ↦ F i ω) P) {W : ℝ → ℝ}
    (hW : IsScaleFunction (ENNReal.ofReal b • PV) W) {t : ℝ} (ht : 0 ≤ t) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    pgf (immTotal T F t) P s = ((W t)⁻¹ / (1 - s * (1 - (W t)⁻¹))) ^ (θ / b) := by
  have hg : Measurable (Function.uncurry fun (a : ℝ) (ω : Sample) ↦ s ^ popSize ω (t - a)) :=
    measurable_const.pow (measurable_popSize.comp
      ((measurable_const.sub measurable_fst).prodMk measurable_snd))
  have h := PoissonProcess.integral_prod_arrivalTime_mark (r := ⟨θ, hθ.le⟩) hθ hT hTind hF hFind
    hTF hg (fun a ω ↦ pow_nonneg hs.1 _) (fun a ω ↦ pow_le_one₀ hs.1 hs.2) t.toNNReal
  have hI := exp_integral_one_sub_pgf_popSize PV hb hν hPV0 hW hs ht
  have hWt : 0 < W t := by
    have h0 := exp_integral_one_sub_pgf_popSize PV hb hν hPV0 hW (left_mem_Icc.2 zero_le_one) ht
    rw [sub_zero, one_mul, add_zero] at h0
    exact h0 ▸ Real.exp_pos _
  have hD : 0 < (1 - s) * W t + s := by
    rw [← hI]
    exact Real.exp_pos _
  have h1 : pgf (immTotal T F t) P s = Real.exp (-(θ * ∫ a in (0 : ℝ)..t,
      (1 - pgf (fun ω ↦ popSize ω a) (measure PV hb hν) s))) := by
    simp only [Real.coe_toNNReal t ht] at h
    rw [intervalIntegral.integral_comp_sub_left
      (fun a ↦ 1 - ∫ x, s ^ popSize x a ∂(measure PV hb hν)) t, sub_self, sub_zero] at h
    simp only [pgf]
    refine Eq.trans ?_ h
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp only [immTotal]
    rw [← Finset.prod_pow_eq_pow_sum]
  have h2 : (W t)⁻¹ / (1 - s * (1 - (W t)⁻¹)) = ((1 - s) * W t + s)⁻¹ := by
    have h3 : 1 - s * (1 - (W t)⁻¹) = ((1 - s) * W t + s) * (W t)⁻¹ := by
      field_simp
      ring
    rw [h3, div_mul_cancel_right₀ (inv_ne_zero hWt.ne')]
  rw [h1, h2, Real.inv_rpow hD.le, ← Real.rpow_neg hD.le, ← hI, ← Real.exp_mul]
  congr 1
  field_simp

/-! ### Extinct families stay extinct -/

-- If some individual is born after time `t ≥ 0`, then some individual is alive at time `t`.
private lemma exists_isAlive_of_lt_birthTime {ω : Sample} {t : ℝ} (ht : 0 ≤ t) {u : List ℕ}
    (hu : IsBorn ω u) (hlt : t < birthTime ω u) : ∃ w, IsAlive ω t w := by
  induction u with
  | nil => exact absurd hlt (not_lt.2 ht)
  | cons j u ih =>
    obtain ⟨h1, h2⟩ := hu
    by_cases h : birthTime ω u ≤ t
    · refine ⟨u, h1, h, (ENNReal.ofReal_le_ofReal ?_).trans h2.le⟩
      have h3 : t < birthTime ω u + birthAge ω u j := hlt
      linarith
    · exact ih h1 (not_le.1 h)

-- If some individual is alive at time `t'`, then some individual is alive at every earlier time
-- `t ≥ 0`.
private lemma exists_isAlive_of_le {ω : Sample} {t t' : ℝ} (ht : 0 ≤ t) (htt' : t ≤ t')
    {u : List ℕ} (hu : IsAlive ω t' u) : ∃ w, IsAlive ω t w := by
  by_cases h : birthTime ω u ≤ t
  · exact ⟨u, hu.1, h, (ENNReal.ofReal_le_ofReal (by linarith)).trans hu.2.2⟩
  · exact exists_isAlive_of_lt_birthTime ht hu.1 (not_le.1 h)

private lemma popSize_eq_zero_iff {ω : Sample} (h : IsRegularTree ω) (t : ℝ) :
    popSize ω t = 0 ↔ ∀ u, ¬ IsAlive ω t u := by
  unfold popSize
  rw [ncard_eq_zero (h.finite_setOf_isAlive t), Set.eq_empty_iff_forall_notMem]
  rfl

private lemma popSize_eq_zero_of_le {ω : Sample} (h : IsRegularTree ω) {t t' : ℝ} (ht : 0 ≤ t)
    (htt' : t ≤ t') (h0 : popSize ω t = 0) : popSize ω t' = 0 := by
  rw [popSize_eq_zero_iff h] at h0 ⊢
  intro u hu
  obtain ⟨w, hw⟩ := exists_isAlive_of_le ht htt' hu
  exact h0 w hw

-- Survival is decided by the population sizes at integer times.
private lemma survives_iff {ω : Sample} (h : IsRegularTree ω) :
    Survives ω ↔ ∀ n : ℕ, popSize ω n ≠ 0 := by
  refine ⟨fun hs n ↦ hs n n.cast_nonneg, fun hs t ht h0 ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge t
  exact hs n (popSize_eq_zero_of_le h ht hn h0)

private lemma eventually_popSize_eq_zero {ω : Sample} (h : IsRegularTree ω) (hs : ¬ Survives ω) :
    ∀ᶠ t : ℝ in atTop, popSize ω t = 0 := by
  unfold Survives at hs
  push Not at hs
  obtain ⟨t, ht, h0⟩ := hs
  filter_upwards [eventually_ge_atTop t] with t' ht'
  exact popSize_eq_zero_of_le h ht ht' h0

/-! ### A maximal bound for a family -/

-- The supremum of `e^{-η r} N_r` over the nonnegative rational times `r`.
private noncomputable def maxSize (η : ℝ) (ω : Sample) : ℝ≥0∞ :=
  ⨆ r : {r : ℚ // 0 ≤ r}, ENNReal.ofReal (Real.exp (-(η * (r : ℝ))) * popSize ω (r : ℝ))

private lemma measurable_maxSize (η : ℝ) : Measurable (maxSize η) :=
  Measurable.iSup fun r ↦ (measurable_const.mul
    (measurable_from_nat.comp (measurable_popSize_apply (r : ℝ)))).ennreal_ofReal

-- The scaled population at a real time `t ≥ 0` is at most three times its supremum over the
-- rational times: the individuals born before `t` are alive shortly before `t`, and those born at
-- `t` are alive shortly after.
private lemma ofReal_exp_mul_popSize_le {ω : Sample} (h : IsRegularTree ω) {η : ℝ} (hη : 0 < η)
    {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal (Real.exp (-(η * t)) * popSize ω t) ≤ 3 * maxSize η ω := by
  have hle : ∀ r : ℝ, 0 ≤ r → (∃ q : ℚ, (q : ℝ) = r) →
      ENNReal.ofReal (Real.exp (-(η * r)) * popSize ω r) ≤ maxSize η ω := by
    rintro r hr ⟨q, rfl⟩
    exact le_iSup (fun r : {r : ℚ // 0 ≤ r} ↦
      ENNReal.ofReal (Real.exp (-(η * (r : ℝ))) * popSize ω (r : ℝ))) ⟨q, by exact_mod_cast hr⟩
  have hfin := h.finite_setOf_isAlive t
  set A : Set (List ℕ) := {u | IsAlive ω t u} with hA
  -- The individuals born before `t` are alive shortly before `t`.
  have h1 : ENNReal.ofReal (Real.exp (-(η * t)) * ({u ∈ A | birthTime ω u < t}.ncard : ℝ)) ≤
      maxSize η ω := by
    rcases ht.eq_or_lt with rfl | ht0
    · have hempty : {u ∈ A | birthTime ω u < 0} = ∅ := by
        ext u
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
        exact fun _ ↦ birthTime_nonneg_of_gap_pos h.gap_pos u
      rw [hempty]
      simp
    · have hev : ∀ᶠ r in 𝓝[<] t, 0 < r ∧ ∀ u ∈ {u ∈ A | birthTime ω u < t}, birthTime ω u < r := by
        refine (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds ht0)).and ?_
        refine (eventually_all_finite (hfin.subset (sep_subset _ _))).2 fun u hu ↦ ?_
        exact eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds hu.2)
      obtain ⟨a, hat, ha⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' ht0).1 hev
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show a < t from hat)
      obtain ⟨hq0, hqu⟩ := ha ⟨hq1, hq2⟩
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hle q hq0.le ⟨q, rfl⟩)
      have hsub : {u ∈ A | birthTime ω u < t} ⊆ {u | IsAlive ω q u} := fun u hu ↦
        ⟨hu.1.1, (hqu u hu).le, (ENNReal.ofReal_le_ofReal (by linarith)).trans hu.1.2.2⟩
      have hcard : ({u ∈ A | birthTime ω u < t}.ncard : ℝ) ≤ popSize ω q := by
        exact_mod_cast ncard_le_ncard hsub (h.finite_setOf_isAlive _)
      exact mul_le_mul (Real.exp_le_exp.2 (by nlinarith)) hcard (Nat.cast_nonneg _)
        (Real.exp_pos _).le
  -- The individuals born at `t` are alive shortly after `t`.
  have h2 : ENNReal.ofReal (Real.exp (-(η * t)) * ({u ∈ A | ¬ birthTime ω u < t}.ncard : ℝ)) ≤
      2 * maxSize η ω := by
    have hev : ∀ᶠ r in 𝓝[>] t, r < t + Real.log 2 / η ∧
        ∀ u ∈ {u ∈ A | ¬ birthTime ω u < t}, ENNReal.ofReal (r - t) ≤ life ω u := by
      refine (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds ?_)).and ?_
      · have := Real.log_pos one_lt_two
        linarith [div_pos this hη]
      refine (eventually_all_finite (hfin.subset (sep_subset _ _))).2 fun u hu ↦ ?_
      have hc : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (r - t)) (𝓝 t) (𝓝 0) := by
        have : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (r - t)) (𝓝 t) (𝓝 (ENNReal.ofReal (t - t))) :=
          ENNReal.tendsto_ofReal ((continuous_id.sub continuous_const).tendsto t)
        simpa using this
      exact eventually_nhdsWithin_of_eventually_nhds
        ((hc.eventually (gt_mem_nhds (h.life_pos u))).mono fun r hr ↦ hr.le)
    obtain ⟨a, hat, ha⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t < a from hat)
    obtain ⟨hq0, hqu⟩ := ha ⟨hq1, hq2⟩
    have hsub : {u ∈ A | ¬ birthTime ω u < t} ⊆ {u | IsAlive ω q u} := fun u hu ↦ by
      have hut : birthTime ω u = t := le_antisymm hu.1.2.1 (not_lt.1 hu.2)
      exact ⟨hu.1.1, by linarith, by rw [hut]; exact hqu u hu⟩
    have hcard : ({u ∈ A | ¬ birthTime ω u < t}.ncard : ℝ) ≤ popSize ω q := by
      exact_mod_cast ncard_le_ncard hsub (h.finite_setOf_isAlive _)
    have hexp : Real.exp (-(η * t)) ≤ 2 * Real.exp (-(η * q)) := by
      have h3 : η * (q - t) ≤ Real.log 2 := by
        have : (q : ℝ) - t ≤ Real.log 2 / η := by linarith
        calc η * (q - t) ≤ η * (Real.log 2 / η) := mul_le_mul_of_nonneg_left this hη.le
          _ = Real.log 2 := by field_simp
      calc Real.exp (-(η * t)) = Real.exp (η * (q - t)) * Real.exp (-(η * q)) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ 2 * Real.exp (-(η * q)) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            calc Real.exp (η * (q - t)) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 h3
              _ = 2 := Real.exp_log two_pos
    calc ENNReal.ofReal (Real.exp (-(η * t)) * ({u ∈ A | ¬ birthTime ω u < t}.ncard : ℝ))
        ≤ ENNReal.ofReal (2 * (Real.exp (-(η * q)) * popSize ω q)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc Real.exp (-(η * t)) * ({u ∈ A | ¬ birthTime ω u < t}.ncard : ℝ)
              ≤ 2 * Real.exp (-(η * q)) * popSize ω q :=
                mul_le_mul hexp hcard (Nat.cast_nonneg _) (by positivity)
            _ = _ := by ring
      _ = 2 * ENNReal.ofReal (Real.exp (-(η * q)) * popSize ω q) := by
          rw [ENNReal.ofReal_mul two_pos.le]
          simp
      _ ≤ 2 * maxSize η ω := by
          gcongr
          exact hle q (by linarith) ⟨q, rfl⟩
  have hsum : popSize ω t = {u ∈ A | birthTime ω u < t}.ncard +
      {u ∈ A | ¬ birthTime ω u < t}.ncard := by
    have hdisj : Disjoint {u ∈ A | birthTime ω u < t} {u ∈ A | ¬ birthTime ω u < t} := by
      refine Set.disjoint_left.2 ?_
      rintro u ⟨_, h3⟩ ⟨_, h4⟩
      exact h4 h3
    rw [← ncard_union_eq hdisj (hfin.subset (sep_subset _ _)) (hfin.subset (sep_subset _ _))]
    unfold popSize
    congr 1
    ext u
    simp only [mem_union, mem_ofPred_eq, hA]
    tauto
  rw [hsum]
  push_cast
  rw [mul_add, ENNReal.ofReal_add (by positivity) (by positivity)]
  calc _ ≤ maxSize η ω + 2 * maxSize η ω := add_le_add h1 h2
    _ = 3 * maxSize η ω := by ring

-- The population of the subtree of a child is part of the population of the tree.
private lemma popSize_subtree_le {ω : Sample} (h : IsRegularTree ω) {j : ℕ}
    (hj : ENNReal.ofReal (birthAge ω [] j) < life ω []) (r : ℝ) :
    popSize (subtree ω j) r ≤ popSize ω (birthAge ω [] j + r) := by
  have hinj : Function.Injective fun u : List ℕ ↦ u ++ [j] := fun _ _ huv ↦
    List.append_left_injective _ huv
  unfold popSize
  rw [← ncard_image_of_injective _ hinj]
  refine ncard_le_ncard ?_ (h.finite_setOf_isAlive _)
  rintro _ ⟨u, hu, rfl⟩
  exact (isAlive_append_singleton _ j u).2 ⟨hj, by simpa using hu⟩

private lemma maxSize_subtree_le {ω : Sample} (h : IsRegularTree ω) {η : ℝ} (hη : 0 < η) {j : ℕ}
    (hj : ENNReal.ofReal (birthAge ω [] j) < life ω []) {K : ℝ} (hK : birthAge ω [] j ≤ K) :
    maxSize η (subtree ω j) ≤ ENNReal.ofReal (3 * Real.exp (η * K)) * maxSize η ω := by
  refine iSup_le fun r ↦ ?_
  have hr : (0 : ℝ) ≤ (r : ℚ) := by exact_mod_cast r.2
  have hpos := birthAge_pos_of_gap_pos (h.gap_pos []) j
  have h1 : Real.exp (-(η * ((r : ℚ) : ℝ))) * popSize (subtree ω j) ((r : ℚ) : ℝ) ≤
      Real.exp (η * K) * (Real.exp (-(η * (birthAge ω [] j + (r : ℚ)))) *
        popSize ω (birthAge ω [] j + (r : ℚ))) := by
    rw [← mul_assoc, ← Real.exp_add]
    refine mul_le_mul (Real.exp_le_exp.2 ?_) (by exact_mod_cast popSize_subtree_le h hj _)
      (Nat.cast_nonneg _) (Real.exp_pos _).le
    nlinarith
  calc ENNReal.ofReal (Real.exp (-(η * ((r : ℚ) : ℝ))) * popSize (subtree ω j) ((r : ℚ) : ℝ))
      ≤ ENNReal.ofReal (Real.exp (η * K) * (Real.exp (-(η * (birthAge ω [] j + (r : ℚ)))) *
        popSize ω (birthAge ω [] j + (r : ℚ)))) := ENNReal.ofReal_le_ofReal h1
    _ = ENNReal.ofReal (Real.exp (η * K)) * ENNReal.ofReal
        (Real.exp (-(η * (birthAge ω [] j + (r : ℚ)))) * popSize ω (birthAge ω [] j + (r : ℚ))) :=
        ENNReal.ofReal_mul (Real.exp_pos _).le
    _ ≤ ENNReal.ofReal (Real.exp (η * K)) * (3 * maxSize η ω) := by
        gcongr
        exact ofReal_exp_mul_popSize_le h hη (by linarith)
    _ = ENNReal.ofReal (3 * Real.exp (η * K)) * maxSize η ω := by
        rw [ENNReal.ofReal_mul (by norm_num), ← mul_assoc, mul_comm (ENNReal.ofReal _) 3]
        simp

section Tail

variable (PV : Measure ℝ≥0∞) [IsProbabilityMeasure PV] {b ν η : ℝ} (hb : 0 < b) (hν : 0 < ν)

-- The tail of the maximal bound of a family, by the first generation.
private lemma one_sub_tail_le (hPV0 : PV {0} = 0) (hη : 0 < η) {K : ℝ} (hK : 0 ≤ K) (x : ℝ≥0∞) :
    1 - (measure PV hb hν).real {ω | x < maxSize η ω} ≤
      ∫ v, Real.exp (-(b * (ageAt K v * (measure PV hb hν).real
        {ω | ENNReal.ofReal (3 * Real.exp (η * K)) * x < maxSize η ω}))) ∂PV := by
  classical
  set μ := measure PV hb hν with hμ
  set L := ENNReal.ofReal (3 * Real.exp (η * K)) with hL
  have hms : ∀ y : ℝ≥0∞, MeasurableSet {ω : Sample | y < maxSize η ω} := fun y ↦
    measurableSet_lt measurable_const (measurable_maxSize η)
  set g : Sample → ℝ := {ω | L * x < maxSize η ω}ᶜ.indicator 1 with hg
  have hgm : Measurable g := measurable_one.indicator (hms _).compl
  have hg0 : ∀ ω, 0 ≤ g ω := fun ω ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) ω
  have hg1 : ∀ ω, g ω ≤ 1 := fun ω ↦
    indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) ω
  have hgint : ∫ ω, g ω ∂μ = 1 - μ.real {ω | L * x < maxSize η ω} := by
    rw [hg, integral_indicator_one (hms _).compl, probReal_compl_eq_one_sub (hms _)]
  have hdec := lintegral_mul_prod_subtree PV hb hν (c := fun _ ↦ 1) measurable_const
    (measurable_ageAt K) (g := fun _ ω ↦ g ω) (hgm.comp measurable_snd)
    (fun _ ω ↦ hg0 ω) (fun _ ω ↦ hg1 ω)
  simp only [one_mul] at hdec
  have hexpm : Measurable fun v ↦ Real.exp (-(b * (ageAt K v * μ.real
      {ω | L * x < maxSize η ω}))) :=
    Real.measurable_exp.comp (measurable_const.mul
      ((measurable_ageAt K).coe_nnreal_real.mul_const _)).neg
  have hle : ENNReal.ofReal (1 - μ.real {ω | x < maxSize η ω}) ≤
      ENNReal.ofReal (∫ v, Real.exp (-(b * (ageAt K v * μ.real
        {ω | L * x < maxSize η ω}))) ∂PV) := by
    rw [ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all _ fun v ↦ (Real.exp_pos _).le)]
    · have h1 : ENNReal.ofReal (1 - μ.real {ω | x < maxSize η ω}) =
          ∫⁻ ω, {ω | x < maxSize η ω}ᶜ.indicator 1 ω ∂μ := by
        rw [lintegral_indicator_one (hms _).compl, ← probReal_compl_eq_one_sub (hms _),
          ofReal_measureReal]
      rw [h1]
      calc ∫⁻ ω, {ω | x < maxSize η ω}ᶜ.indicator 1 ω ∂μ
          ≤ ∫⁻ ω, ∏ j ∈ Finset.range (birthCount ω [] (ageAt K (life ω []))),
              ENNReal.ofReal (g (subtree ω j)) ∂μ := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_isRegularTree PV hb hν hPV0] with ω hω
            by_cases hx : x < maxSize η ω
            · rw [indicator_of_notMem (by simpa using hx)]
              exact zero_le
            · rw [indicator_of_mem (by simpa using hx)]
              refine le_of_eq (Finset.prod_eq_one fun j hj ↦ ?_).symm
              obtain ⟨h2, h3⟩ := (hω.lt_birthCount_ageAt_iff hK).1 (Finset.mem_range.1 hj)
              have h4 : maxSize η (subtree ω j) ≤ L * x :=
                (maxSize_subtree_le hω hη h3 h2).trans (by gcongr; exact not_lt.1 hx)
              rw [hg, indicator_of_mem (by simpa using h4)]
              simp
        _ = _ := by
            rw [hdec]
            refine lintegral_congr fun v ↦ ?_
            congr 3
            rw [hgint, intervalIntegral.integral_const, smul_eq_mul]
            ring
    · refine Integrable.of_bound hexpm.aestronglyMeasurable 1 (ae_of_all _ fun v ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun v ↦ (Real.exp_pos _).le)).1 hle

private lemma integrable_ageAt (K : ℝ) : Integrable (fun v ↦ (ageAt K v : ℝ)) PV := by
  refine Integrable.of_bound (measurable_ageAt K).coe_nnreal_real.aestronglyMeasurable
    (ENNReal.ofReal K).toReal (ae_of_all _ fun v ↦ ?_)
  rw [Real.norm_of_nonneg (ageAt K v).coe_nonneg]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (min_le_left _ _)

private lemma ageAt_le {K : ℝ} (hK : 0 ≤ K) (v : ℝ≥0∞) : (ageAt K v : ℝ) ≤ K := by
  have h : (ageAt K v : ℝ) ≤ (ENNReal.ofReal K).toReal :=
    ENNReal.toReal_mono ENNReal.ofReal_ne_top (min_le_left _ _)
  rwa [ENNReal.toReal_ofReal hK] at h

include hb in
-- In the supercritical case the ancestor bears more than one child on average by a large enough
-- age.
private lemma exists_one_lt_mean (hsuper : 1 < ∫⁻ r, r ∂(ENNReal.ofReal b • PV)) :
    ∃ K : ℝ, 0 ≤ K ∧ 1 < b * ∫ v, (ageAt K v : ℝ) ∂PV := by
  have hsup : ∫⁻ r, r ∂(ENNReal.ofReal b • PV) =
      ⨆ n : ℕ, ENNReal.ofReal b * ∫⁻ v, min (ENNReal.ofReal n) v ∂PV := by
    rw [lintegral_smul_measure, smul_eq_mul, ← ENNReal.mul_iSup, ← lintegral_iSup
      (f := fun (n : ℕ) (v : ℝ≥0∞) ↦ min (ENNReal.ofReal n) v)
      (fun n ↦ measurable_const.min measurable_id)
      (fun m n hmn v ↦ min_le_min_right v (ENNReal.ofReal_le_ofReal (by exact_mod_cast hmn)))]
    congr 1
    refine lintegral_congr fun v ↦ ?_
    simp only [ENNReal.ofReal_natCast]
    rw [← iSup_inf_eq, ENNReal.iSup_natCast, top_inf_eq]
  rw [hsup] at hsuper
  obtain ⟨n, hn⟩ := lt_iSup_iff.1 hsuper
  refine ⟨n, n.cast_nonneg, ?_⟩
  have h1 : ENNReal.ofReal (b * ∫ v, (ageAt (n : ℝ) v : ℝ) ∂PV) =
      ENNReal.ofReal b * ∫⁻ v, min (ENNReal.ofReal n) v ∂PV := by
    rw [ENNReal.ofReal_mul hb.le, ofReal_integral_eq_lintegral_ofReal (integrable_ageAt PV n)
      (ae_of_all _ fun v ↦ (ageAt (n : ℝ) v).coe_nonneg)]
    congr 1
    refine lintegral_congr fun v ↦ ?_
    rw [ENNReal.ofReal_coe_nnreal, ageAt, ENNReal.coe_toNNReal
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_left _ _))]
  rw [← h1] at hn
  exact ENNReal.one_lt_ofReal.1 hn

-- A bounded nonnegative sequence with `u (n + m) ≤ c u n` for large `n`, where `c < 1`, is
-- summable.
private lemma summable_of_add_le {u : ℕ → ℝ} (h0 : ∀ n, 0 ≤ u n) (h1 : ∀ n, u n ≤ 1) {c : ℝ}
    (hc : c < 1) {m n₀ : ℕ} (h : ∀ n, n₀ ≤ n → u (n + m) ≤ c * u n) : Summable u := by
  rw [← summable_nat_add_iff n₀]
  refine summable_of_sum_range_le (c := m / (1 - c)) (fun n ↦ h0 _) fun N ↦ ?_
  rw [le_div_iff₀ (sub_pos.2 hc)]
  have h2 : ∑ i ∈ Finset.range N, u (i + n₀) ≤ ∑ i ∈ Finset.range (m + N), u (i + n₀) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun i _ _ ↦ h0 _
  rw [Finset.sum_range_add] at h2
  have h3 : ∑ i ∈ Finset.range m, u (i + n₀) ≤ m := by
    calc ∑ i ∈ Finset.range m, u (i + n₀) ≤ ∑ _i ∈ Finset.range m, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ h1 _
      _ = m := by simp
  have h4 : ∑ i ∈ Finset.range N, u (m + i + n₀) ≤ c * ∑ i ∈ Finset.range N, u (i + n₀) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have := h (i + n₀) (by omega)
    rwa [show i + n₀ + m = m + i + n₀ by omega] at this
  linarith

-- In the supercritical case, if the maximal bound of a family is almost surely finite, then its
-- tail along any geometric sequence is summable.
private lemma summable_tail (hPV0 : PV {0} = 0) (hη : 0 < η)
    (hsuper : 1 < ∫⁻ r, r ∂(ENNReal.ofReal b • PV))
    (hfin : ∀ᵐ ω ∂(measure PV hb hν), maxSize η ω ≠ ∞) {a : ℝ} (ha : 1 < a) :
    Summable fun n : ℕ ↦ (measure PV hb hν).real {ω | ENNReal.ofReal (a ^ n) < maxSize η ω} := by
  obtain ⟨K, hK, hm⟩ := exists_one_lt_mean PV hb hsuper
  set μ := measure PV hb hν with hμ
  set L : ℝ := 3 * Real.exp (η * K) with hL
  set M : ℝ := b * ∫ v, (ageAt K v : ℝ) ∂PV with hM
  set u : ℕ → ℝ := fun n ↦ μ.real {ω | ENNReal.ofReal (a ^ n) < maxSize η ω} with hu
  have hms : ∀ y : ℝ≥0∞, MeasurableSet {ω : Sample | y < maxSize η ω} := fun y ↦
    measurableSet_lt measurable_const (measurable_maxSize η)
  -- The tail tends to `0`.
  have hu0 : Tendsto u atTop (𝓝 0) := by
    have hanti : Antitone fun n : ℕ ↦ {ω : Sample | ENNReal.ofReal (a ^ n) < maxSize η ω} :=
      fun m n hmn ω hω ↦ lt_of_le_of_lt
        (ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ ha.le hmn)) hω
    have h1 := tendsto_measure_iInter_atTop (μ := μ) (fun n ↦ (hms _).nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩
    have h2 : μ (⋂ n : ℕ, {ω : Sample | ENNReal.ofReal (a ^ n) < maxSize η ω}) = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hfin)
      simp only [mem_iInter, mem_ofPred_eq] at hω
      simp only [mem_ofPred_eq, not_not]
      have h3 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (a ^ n)) atTop (𝓝 ∞) :=
        ENNReal.tendsto_ofReal_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt ha)
      exact top_le_iff.1 (le_of_tendsto' h3 fun n ↦ (hω n).le)
    rw [h2] at h1
    have h4 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    rwa [ENNReal.toReal_zero] at h4
  -- One step of the recursion.
  have hstep : ∀ x : ℝ≥0∞, M * μ.real {ω | ENNReal.ofReal L * x < maxSize η ω} ≤
      (1 + b * K * μ.real {ω | ENNReal.ofReal L * x < maxSize η ω}) *
        μ.real {ω | x < maxSize η ω} := by
    intro x
    set q := μ.real {ω | ENNReal.ofReal L * x < maxSize η ω} with hq
    have hq0 : 0 ≤ q := measureReal_nonneg
    have h1 := one_sub_tail_le PV hb hν hPV0 hη hK x
    have hD : 0 < 1 + b * K * q := by positivity
    have h2 : ∀ v, Real.exp (-(b * (ageAt K v * q))) ≤
        1 - (ageAt K v : ℝ) * (b * q / (1 + b * K * q)) := by
      intro v
      have hv0 : 0 ≤ (ageAt K v : ℝ) := (ageAt K v).coe_nonneg
      set y := b * (ageAt K v * q) with hy
      have hy0 : 0 ≤ y := by positivity
      have hyK : y ≤ b * K * q := by
        have := mul_le_mul_of_nonneg_right (ageAt_le hK v) hq0
        calc y ≤ b * (K * q) := mul_le_mul_of_nonneg_left this hb.le
          _ = b * K * q := by ring
      have h3 : Real.exp (-y) ≤ (1 + y)⁻¹ := by
        rw [Real.exp_neg]
        exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp y])
      have h4 : (1 + y)⁻¹ = 1 - y / (1 + y) := by
        field_simp
        ring
      have h5 : y / (1 + b * K * q) ≤ y / (1 + y) :=
        div_le_div_of_nonneg_left hy0 (by positivity) (by linarith)
      have h6 : (ageAt K v : ℝ) * (b * q / (1 + b * K * q)) = y / (1 + b * K * q) := by
        rw [hy]
        ring
      rw [h6]
      linarith
    have hi := integrable_ageAt PV K
    have h7 : ∫ v, Real.exp (-(b * (ageAt K v * q))) ∂PV ≤
        1 - (∫ v, (ageAt K v : ℝ) ∂PV) * (b * q / (1 + b * K * q)) := by
      calc ∫ v, Real.exp (-(b * (ageAt K v * q))) ∂PV
          ≤ ∫ v, (1 - (ageAt K v : ℝ) * (b * q / (1 + b * K * q))) ∂PV := by
            refine integral_mono_of_nonneg (ae_of_all _ fun v ↦ (Real.exp_pos _).le)
              ((integrable_const _).sub (hi.mul_const _)) (ae_of_all _ h2)
        _ = _ := by
            rw [integral_sub (integrable_const _) (hi.mul_const _), integral_mul_const]
            simp
    have h8 : (∫ v, (ageAt K v : ℝ) ∂PV) * (b * q / (1 + b * K * q)) ≤
        μ.real {ω | x < maxSize η ω} := by
      have : 1 - μ.real {ω | x < maxSize η ω} ≤ ∫ v, Real.exp (-(b * (ageAt K v * q))) ∂PV := h1
      linarith
    calc M * q = (1 + b * K * q) * ((∫ v, (ageAt K v : ℝ) ∂PV) * (b * q / (1 + b * K * q))) := by
          rw [hM]
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h8 hD.le
  -- The ratio of the geometric decay.
  obtain ⟨m, hm'⟩ := pow_unbounded_of_one_lt L ha
  have hL1 : 1 ≤ L := by
    have : 1 ≤ Real.exp (η * K) := Real.one_le_exp (by positivity)
    rw [hL]
    linarith
  have hev : ∀ᶠ n in atTop, 1 + b * K * u n ≤ (1 + M) / 2 := by
    have h1 : Tendsto (fun n ↦ 1 + b * K * u n) atTop (𝓝 (1 + b * K * 0)) :=
      tendsto_const_nhds.add (hu0.const_mul _)
    refine (h1.eventually (gt_mem_nhds ?_)).mono fun n hn ↦ hn.le
    linarith
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hev
  have hM0 : 0 < M := by linarith
  refine summable_of_add_le (fun n ↦ measureReal_nonneg) (fun n ↦ measureReal_le_one)
    (c := (1 + M) / 2 / M) (m := m) (n₀ := n₀) ?_ fun n hn ↦ ?_
  · rw [div_lt_one hM0]
    linarith
  · have h1 := hstep (ENNReal.ofReal (a ^ n))
    rw [← ENNReal.ofReal_mul (by linarith)] at h1
    set q := μ.real {ω | ENNReal.ofReal (L * a ^ n) < maxSize η ω} with hq
    have han : 0 < a ^ n := pow_pos (by linarith) n
    have h2 : q ≤ u n := measureReal_mono fun ω hω ↦ lt_of_le_of_lt
      (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left han.le hL1)) hω
    have h3 : u (n + m) ≤ q := measureReal_mono fun ω hω ↦ lt_of_le_of_lt
      (ENNReal.ofReal_le_ofReal (by
        rw [pow_add, mul_comm]
        exact mul_le_mul_of_nonneg_left hm'.le han.le)) hω
    have h4 : 1 + b * K * q ≤ (1 + M) / 2 := by
      have := mul_le_mul_of_nonneg_left h2 (mul_nonneg hb.le hK)
      linarith [hn₀ n hn]
    have h5 : M * q ≤ (1 + M) / 2 * u n :=
      h1.trans (mul_le_mul_of_nonneg_right h4 measureReal_nonneg)
    refine h3.trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hM0]
    linarith

end Tail

/-! ### The limit of the total population -/

-- A family whose scaled size converges has a finite maximal bound.
private lemma maxSize_ne_top {ω : Sample} (h : IsRegularTree ω) {η L : ℝ} (hη : 0 < η)
    (hL : Tendsto (fun t : ℝ ↦ Real.exp (-(η * t)) * (popSize ω t : ℝ)) atTop (𝓝 L)) :
    maxSize η ω ≠ ∞ := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hL.eventually (gt_mem_nhds (lt_add_one L)))
  set B : Set (List ℕ) := {u | IsBorn ω u ∧ birthTime ω u ≤ K} with hB
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := max (L + 1) B.ncard))
    (iSup_le fun r ↦ ENNReal.ofReal_le_ofReal ?_)
  have hr : (0 : ℝ) ≤ (r : ℚ) := by exact_mod_cast r.2
  by_cases hrK : K ≤ ((r : ℚ) : ℝ)
  · exact (hK _ hrK).le.trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    have h1 : (popSize ω ((r : ℚ) : ℝ) : ℝ) ≤ B.ncard := by
      have hsub : {u | IsAlive ω ((r : ℚ) : ℝ) u} ⊆ B := fun u hu ↦
        ⟨hu.1, hu.2.1.trans (not_le.1 hrK).le⟩
      exact_mod_cast ncard_le_ncard hsub (h.finite_born K)
    refine (mul_le_of_le_one_left (Nat.cast_nonneg _) (Real.exp_le_one_iff.2 ?_)).trans h1
    nlinarith

omit [MeasurableSpace Ω] in
private lemma tendsto_famLimit_of_not_survives {F : ℕ → Ω → Sample} {η : ℝ} {j : ℕ} {ω : Ω}
    (h : IsRegularTree (F j ω)) (hs : ¬ Survives (F j ω)) :
    Tendsto (fun t : ℝ ↦ Real.exp (-(η * t)) * (popSize (F j ω) t : ℝ)) atTop
        (𝓝 (famLimit F η j ω)) ∧ famLimit F η j ω = 0 := by
  have h0 : Tendsto (fun t : ℝ ↦ Real.exp (-(η * t)) * (popSize (F j ω) t : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_popSize_eq_zero h hs] with t ht
      simp [ht])
  have hex : ∃ L : ℝ, Tendsto (fun t : ℝ ↦ Real.exp (-(η * t)) * (popSize (F j ω) t : ℝ)) atTop
      (𝓝 L) := ⟨0, h0⟩
  have h1 : famLimit F η j ω = Classical.choose hex := by
    unfold famLimit
    exact dite_eq_left hex
  have h2 : Tendsto (fun t : ℝ ↦ Real.exp (-(η * t)) * (popSize (F j ω) t : ℝ)) atTop
      (𝓝 (famLimit F η j ω)) := by
    rw [h1]
    exact Classical.choose_spec hex
  exact ⟨h2, tendsto_nhds_unique h2 h0⟩

omit [MeasurableSpace Ω] in
-- The scaled total population converges to the sum of the scaled limits of the families, on a path
-- where the arrival times grow, each family converges, and the maximal bounds of the families,
-- scaled to their arrival times, are summable.
private lemma tendsto_immTotal {T : ℕ → Ω → ℝ} {F : ℕ → Ω → Sample} {η : ℝ} (hη : 0 < η) {ω : Ω}
    (hT : ∀ i, 0 < T i ω) (hTfin : ∀ t : ℝ, {n | PoissonProcess.arrivalTime T (n + 1) ω ≤ t}.Finite)
    (hF : ∀ i, IsRegularTree (F i ω))
    (hlim : ∀ i, Tendsto (fun t : ℝ ↦ Real.exp (-(η * t)) * (popSize (F i ω) t : ℝ)) atTop
      (𝓝 (famLimit F η i ω)))
    (hsum : Summable fun i ↦ 3 * Real.exp (-(η * PoissonProcess.arrivalTime T (i + 1) ω)) *
      (maxSize η (F i ω)).toReal) :
    Summable (fun i ↦ Real.exp (-(η * PoissonProcess.arrivalTime T (i + 1) ω)) *
        famLimit F η i ω) ∧
      Tendsto (fun t : ℝ ↦ Real.exp (-(η * t)) * (immTotal T F t ω : ℝ)) atTop
        (𝓝 (∑' i, Real.exp (-(η * PoissonProcess.arrivalTime T (i + 1) ω)) *
          famLimit F η i ω)) := by
  set S : ℕ → ℝ := fun i ↦ PoissonProcess.arrivalTime T (i + 1) ω with hS
  set B : ℕ → ℝ := fun i ↦ 3 * Real.exp (-(η * S i)) * (maxSize η (F i ω)).toReal with hB
  -- The bound of each family.
  have hbd : ∀ i (t : ℝ), 0 ≤ t →
      Real.exp (-(η * t)) * (popSize (F i ω) t : ℝ) ≤ 3 * (maxSize η (F i ω)).toReal := by
    intro i t ht
    have h1 := ofReal_exp_mul_popSize_le (hF i) hη ht
    have h2 : 3 * maxSize η (F i ω) ≠ ∞ :=
      ENNReal.mul_ne_top (by simp) (maxSize_ne_top (hF i) hη (hlim i))
    have h3 := (ENNReal.ofReal_le_iff_le_toReal h2).1 h1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h3
  have hlim0 : ∀ i, 0 ≤ famLimit F η i ω := fun i ↦
    ge_of_tendsto' (hlim i) fun t ↦ mul_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _)
  have hlimB : ∀ i, famLimit F η i ω ≤ 3 * (maxSize η (F i ω)).toReal := fun i ↦
    le_of_tendsto (hlim i) (by
      filter_upwards [eventually_ge_atTop 0] with t ht using hbd i t ht)
  refine ⟨Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (Real.exp_pos _).le (hlim0 i))
    (fun i ↦ ?_) hsum, ?_⟩
  · calc Real.exp (-(η * S i)) * famLimit F η i ω
        ≤ Real.exp (-(η * S i)) * (3 * (maxSize η (F i ω)).toReal) :=
          mul_le_mul_of_nonneg_left (hlimB i) (Real.exp_pos _).le
      _ = B i := by simp only [hB]; ring
  -- The contribution of family `i` at time `t`.
  set f : ℝ → ℕ → ℝ := fun t i ↦ if i < PoissonProcess.count T t.toNNReal ω then
    Real.exp (-(η * S i)) * (Real.exp (-(η * (t - S i))) * (popSize (F i ω) (t - S i) : ℝ))
    else 0 with hf
  have hfsum : ∀ t, Real.exp (-(η * t)) * (immTotal T F t ω : ℝ) = ∑' i, f t i := by
    intro t
    rw [tsum_eq_sum (s := Finset.range (PoissonProcess.count T t.toNNReal ω))
      (fun i hi ↦ ite_eq_right (by simpa using hi))]
    simp only [immTotal]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [ite_eq_left (Finset.mem_range.1 hi), ← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp_rw [hfsum]
  refine tendsto_tsum_of_dominated_convergence hsum (fun i ↦ ?_) ?_
  · have hev : ∀ᶠ t : ℝ in atTop, f t i = Real.exp (-(η * S i)) *
        (Real.exp (-(η * (t - S i))) * (popSize (F i ω) (t - S i) : ℝ)) := by
      filter_upwards [eventually_ge_atTop (max 0 (S i))] with t ht
      simp only [hf]
      refine ite_eq_left ?_
      have h1 : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ((le_max_left _ _).trans ht)
      rw [PoissonProcess.lt_count_iff (fun i ↦ (hT i).le) (hTfin _), h1]
      exact (le_max_right _ _).trans ht
    refine Tendsto.congr' (hev.mono fun t ht ↦ ht.symm) ?_
    refine Tendsto.const_mul _ ?_
    exact (hlim i).comp (tendsto_atTop_add_const_right _ _ tendsto_id)
  · filter_upwards [eventually_ge_atTop 0] with t ht i
    simp only [hf]
    split_ifs with hi
    · have h1 : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht
      have h2 : S i ≤ t := by
        have := PoissonProcess.arrivalTime_le_of_lt_count (fun i ↦ (hT i).le) hi
        rwa [h1] at this
      rw [Real.norm_of_nonneg (by positivity)]
      calc Real.exp (-(η * S i)) * (Real.exp (-(η * (t - S i))) * (popSize (F i ω) (t - S i) : ℝ))
          ≤ Real.exp (-(η * S i)) * (3 * (maxSize η (F i ω)).toReal) :=
            mul_le_mul_of_nonneg_left (hbd i _ (sub_nonneg.2 h2)) (Real.exp_pos _).le
        _ = 3 * Real.exp (-(η * S i)) * (maxSize η (F i ω)).toReal := by ring
    · rw [norm_zero]
      positivity

-- Almost surely every family is regular and its scaled size converges to its limit, which vanishes
-- when the family goes extinct.
private lemma ae_families (PV : Measure ℝ≥0∞) [IsProbabilityMeasure PV] (hPV0 : PV {0} = 0)
    {b ν η : ℝ} (hb : 0 < b) (hν : 0 < ν) {F : ℕ → Ω → Sample}
    (hF : ∀ i, HasLaw (F i) (measure PV hb hν) P)
    (hLIM : ∀ j, ∀ᵐ ω ∂P, Survives (F j ω) →
      Tendsto (fun t : ℝ ↦ Real.exp (-(η * t)) * (popSize (F j ω) t : ℝ)) atTop
        (𝓝 (famLimit F η j ω))) :
    ∀ᵐ ω ∂P, ∀ j, IsRegularTree (F j ω) ∧
      Tendsto (fun t : ℝ ↦ Real.exp (-(η * t)) * (popSize (F j ω) t : ℝ)) atTop
        (𝓝 (famLimit F η j ω)) ∧ (¬ Survives (F j ω) → famLimit F η j ω = 0) := by
  rw [ae_all_iff]
  intro j
  have hreg : ∀ᵐ ω ∂P, IsRegularTree (F j ω) := by
    refine ae_of_ae_map (hF j).aemeasurable ?_
    rw [(hF j).map_eq]
    exact ae_isRegularTree PV hb hν hPV0
  filter_upwards [hreg, hLIM j] with ω h1 h2
  by_cases hs : Survives (F j ω)
  · exact ⟨h1, h2 hs, fun h ↦ absurd hs h⟩
  · have h3 := tendsto_famLimit_of_not_survives (η := η) h1 hs
    exact ⟨h1, h3.1, fun _ ↦ h3.2⟩

-- Almost surely the maximal bounds of the families, scaled to their arrival times, are summable.
private lemma ae_summable_maxSize (PV : Measure ℝ≥0∞) [IsProbabilityMeasure PV]
    (hPV0 : PV {0} = 0) {b θ ν η : ℝ} (hb : 0 < b) (hθ : 0 < θ) (hν : 0 < ν) (hη : 0 < η)
    (hsuper : 1 < ∫⁻ r, r ∂(ENNReal.ofReal b • PV)) {T : ℕ → Ω → ℝ} {F : ℕ → Ω → Sample}
    (hT : ∀ i, HasLaw (T i) (expMeasure θ) P) (hTind : iIndepFun T P)
    (hF : ∀ i, HasLaw (F i) (measure PV hb hν) P)
    (hfin : ∀ᵐ ω ∂P, ∀ j, maxSize η (F j ω) ≠ ∞) :
    ∀ᵐ ω ∂P, Summable fun i ↦
      3 * Real.exp (-(η * PoissonProcess.arrivalTime T (i + 1) ω)) *
        (maxSize η (F i ω)).toReal := by
  have hP : IsProbabilityMeasure P := hTind.isProbabilityMeasure
  set a := Real.exp (η / (4 * θ)) with ha
  have ha1 : 1 < a := Real.one_lt_exp_iff.2 (by positivity)
  have hms : ∀ y : ℝ≥0∞, MeasurableSet {ω : Sample | y < maxSize η ω} := fun y ↦
    measurableSet_lt measurable_const (measurable_maxSize η)
  -- Borel–Cantelli for the maximal bounds.
  have hfin' : ∀ᵐ ω ∂(measure PV hb hν), maxSize η ω ≠ ∞ := by
    have hm : MeasurableSet {ω : Sample | maxSize η ω ≠ ∞} :=
      ((measurable_maxSize η) (measurableSet_singleton ∞)).compl
    rw [← (hF 0).map_eq, ae_map_iff (hF 0).aemeasurable hm]
    filter_upwards [hfin] with ω hω using hω 0
  have hsum := summable_tail PV hb hν hPV0 hη hsuper hfin' ha1
  have hBC : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ {ω | ENNReal.ofReal (a ^ n) < maxSize η (F n ω)} := by
    refine ae_eventually_notMem ?_
    have h1 : ∀ n : ℕ, P {ω | ENNReal.ofReal (a ^ n) < maxSize η (F n ω)} =
        ENNReal.ofReal ((measure PV hb hν).real {ω | ENNReal.ofReal (a ^ n) < maxSize η ω}) := by
      intro n
      rw [ofReal_measureReal, ← (hF n).map_eq,
        Measure.map_apply_of_aemeasurable (hF n).aemeasurable (hms _)]
      rfl
    simp_rw [h1]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ measureReal_nonneg) hsum]
    exact ENNReal.ofReal_ne_top
  -- The law of large numbers for the arrival times.
  have hLLN : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, T i ω) / n) atTop
      (𝓝 (∫ ω, T 0 ω ∂P)) :=
    strong_law_ae_real T ((hT 0).integrable_comp (integrable_id_expMeasure hθ))
      (fun i j hij ↦ hTind.indepFun hij) fun i ↦ (hT i).identDistrib (hT 0)
  have hmean : ∫ ω, T 0 ω ∂P = θ⁻¹ := by
    rw [← integral_id_expMeasure hθ, ← (hT 0).map_eq,
      integral_map (f := fun x ↦ x) (hT 0).aemeasurable aestronglyMeasurable_id]
  rw [hmean] at hLLN
  filter_upwards [hBC, hLLN, hfin] with ω h1 h2 h3
  have h4 : ∀ᶠ n : ℕ in atTop, (2 * θ)⁻¹ < (∑ i ∈ Finset.range n, T i ω) / n :=
    h2.eventually (lt_mem_nhds (inv_strictAnti₀ hθ (by linarith)))
  have h5 : ∀ᶠ n : ℕ in atTop, (2 * θ)⁻¹ < (∑ i ∈ Finset.range (n + 1), T i ω) / (n + 1 : ℕ) :=
    (tendsto_add_atTop_nat 1).eventually h4
  refine Summable.of_norm_bounded_eventually_nat (g := fun n : ℕ ↦ 3 * (a⁻¹) ^ n)
    ((summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ ha1)).mul_left 3) ?_
  filter_upwards [h1, h5] with n hn1 hn2
  have h6 : (maxSize η (F n ω)).toReal ≤ a ^ n := by
    have h7 : maxSize η (F n ω) ≤ ENNReal.ofReal (a ^ n) := not_lt.1 hn1
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h7
  have h8 : (n : ℝ) / (2 * θ) ≤ PoissonProcess.arrivalTime T (n + 1) ω := by
    have h9 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [lt_div_iff₀ h9] at hn2
    push_cast at hn2
    have : (n : ℝ) / (2 * θ) ≤ (2 * θ)⁻¹ * (n + 1) := by
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    exact this.trans hn2.le
  rw [Real.norm_of_nonneg (by positivity)]
  have h10 : Real.exp (-(η * PoissonProcess.arrivalTime T (n + 1) ω)) ≤ (a⁻¹) ^ n * (a⁻¹) ^ n := by
    rw [← mul_pow, ha, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have h11 := mul_le_mul_of_nonneg_left h8 hη.le
    have h12 : (n : ℝ) * (-(η / (4 * θ)) + -(η / (4 * θ))) = -(η * (n / (2 * θ))) := by
      field_simp
      ring
    rw [h12]
    linarith
  calc 3 * Real.exp (-(η * PoissonProcess.arrivalTime T (n + 1) ω)) * (maxSize η (F n ω)).toReal
      ≤ 3 * ((a⁻¹) ^ n * (a⁻¹) ^ n) * a ^ n := by gcongr
    _ = 3 * (a⁻¹) ^ n := by
        rw [inv_pow]
        field_simp

/-! ### Measurable versions of the survival mark and of the limit of a family -/

-- The set of outcomes with a living individual at every integer time.
private def survivors : Set Sample := {ω | ∀ n : ℕ, popSize ω n ≠ 0}

private lemma measurableSet_survivors : MeasurableSet survivors := by
  have h : survivors = ⋂ n : ℕ, (fun ω : Sample ↦ popSize ω n) ⁻¹' {0}ᶜ := by
    ext ω
    simp [survivors]
  rw [h]
  exact MeasurableSet.iInter fun n ↦
    (measurable_popSize_apply (n : ℝ)) (measurableSet_singleton 0).compl

-- The survival mark, read at the integer times.
private noncomputable def mark (ω : Sample) : Bool :=
  haveI := Classical.propDecidable (ω ∈ survivors)
  if ω ∈ survivors then true else false

private lemma measurable_mark : Measurable mark := by
  unfold mark
  exact Measurable.ite measurableSet_survivors measurable_const measurable_const

private lemma mark_eq_true_iff {ω : Sample} : mark ω = true ↔ ω ∈ survivors := by
  unfold mark
  split_ifs with h <;> simp [h]

private lemma mark_eq_true_iff_survives {ω : Sample} (h : IsRegularTree ω) :
    mark ω = true ↔ Survives ω :=
  mark_eq_true_iff.trans (survives_iff h).symm

-- The limit of the scaled size of a family along the integer times.
private noncomputable def limitSize (η : ℝ) (ω : Sample) : ℝ :=
  max 0 (limsup (fun n : ℕ ↦ Real.exp (-(η * n)) * (popSize ω n : ℝ)) atTop)

private lemma measurable_limitSize (η : ℝ) : Measurable (limitSize η) :=
  measurable_const.max (Measurable.limsup fun n ↦ measurable_const.mul
    (measurable_from_nat.comp (measurable_popSize_apply (n : ℝ))))

private lemma limitSize_nonneg (η : ℝ) (ω : Sample) : 0 ≤ limitSize η ω := le_max_left _ _

private lemma limitSize_eq {η L : ℝ} {ω : Sample}
    (h : Tendsto (fun t : ℝ ↦ Real.exp (-(η * t)) * (popSize ω t : ℝ)) atTop (𝓝 L)) :
    limitSize η ω = L := by
  have h1 : Tendsto (fun n : ℕ ↦ Real.exp (-(η * n)) * (popSize ω n : ℝ)) atTop (𝓝 L) :=
    h.comp tendsto_natCast_atTop_atTop
  have h2 : 0 ≤ L := ge_of_tendsto' h1 fun n ↦ by positivity
  rw [limitSize, h1.limsup_eq, max_eq_right h2]

/-! ### The surviving families -/

omit [MeasurableSpace Ω] in
private lemma survIdx_zero_spec {F : ℕ → Ω → Sample} {ω : Ω} (h : ∃ j, Survives (F j ω)) :
    Survives (F (survIdx F 0 ω) ω) ∧ ∀ m < survIdx F 0 ω, ¬ Survives (F m ω) := by
  let _ : DecidablePred (fun j ↦ Survives (F j ω)) := fun j ↦ Classical.propDecidable _
  have h1 : survIdx F 0 ω = Nat.find h := by
    unfold survIdx
    exact dite_eq_left h
  rw [h1]
  exact ⟨Nat.find_spec h, fun m hm ↦ Nat.find_min h hm⟩

omit [MeasurableSpace Ω] in
private lemma survIdx_succ_spec {F : ℕ → Ω → Sample} {ω : Ω} {i : ℕ}
    (h : ∃ j, survIdx F i ω < j ∧ Survives (F j ω)) :
    (survIdx F i ω < survIdx F (i + 1) ω ∧ Survives (F (survIdx F (i + 1) ω) ω)) ∧
      ∀ m < survIdx F (i + 1) ω, ¬ (survIdx F i ω < m ∧ Survives (F m ω)) := by
  let _ : DecidablePred (fun j ↦ survIdx F i ω < j ∧ Survives (F j ω)) := fun j ↦
    Classical.propDecidable _
  have h1 : survIdx F (i + 1) ω = Nat.find h := by
    conv_lhs => unfold survIdx
    exact dite_eq_left h
  rw [h1]
  exact ⟨Nat.find_spec h, fun m hm ↦ Nat.find_min h hm⟩

omit [MeasurableSpace Ω] in
-- When infinitely many families survive, the index of the `i`-th surviving family is that of the
-- `(i + 1)`-th marked term of the sequence of the survival marks.
private lemma survIdx_eq_markIndex {F : ℕ → Ω → Sample} {ω : Ω} {x : ℕ → Bool}
    (hx : ∀ j, x j = true ↔ Survives (F j ω)) (hinf : {j | x j = true}.Infinite) (i : ℕ) :
    survIdx F i ω = markIndex x i := by
  have key : x (survIdx F i ω) = true ∧ Nat.count (fun j ↦ x j = true) (survIdx F i ω) = i := by
    induction i with
    | zero =>
      have hex : ∃ j, Survives (F j ω) := by
        obtain ⟨j, hj⟩ := hinf.nonempty
        exact ⟨j, (hx j).1 hj⟩
      obtain ⟨h1, h2⟩ := survIdx_zero_spec hex
      exact ⟨(hx _).2 h1, Nat.count_of_forall_not fun m hm hxm ↦ h2 m hm ((hx m).1 hxm)⟩
    | succ i ih =>
      have hex : ∃ j, survIdx F i ω < j ∧ Survives (F j ω) := by
        obtain ⟨j, hj, hlt⟩ := hinf.exists_gt (survIdx F i ω)
        exact ⟨j, hlt, (hx j).1 hj⟩
      obtain ⟨⟨h1, h2⟩, h3⟩ := survIdx_succ_spec hex
      refine ⟨(hx _).2 h2, ?_⟩
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt h1
      have hmin : ∀ k < d, ¬ x (survIdx F i ω + 1 + k) = true := fun k hk hxk ↦
        h3 (survIdx F i ω + 1 + k) (by omega) ⟨by omega, (hx _).1 hxk⟩
      rw [show survIdx F (i + 1) ω = survIdx F i ω + 1 + d by omega, Nat.count_add,
        Nat.count_succ, Nat.count_of_forall_not hmin, ih.2]
      simp [ih.1]
  exact (markIndex_eq key.1 key.2).symm

/-! ### The laws of the surviving families -/

section Laws

variable {PV : Measure ℝ≥0∞} [IsProbabilityMeasure PV] {b θ ν η c : ℝ} {hb : 0 < b} {hν : 0 < ν}
  {T : ℕ → Ω → ℝ} {F : ℕ → Ω → Sample}

-- Almost surely the measurable versions of the survival mark and of the limit agree with them for
-- every family, and an extinct family has limit `0`.
private lemma ae_versions (hPV0 : PV {0} = 0) (hF : ∀ i, HasLaw (F i) (measure PV hb hν) P)
    (hLIM : ∀ j, ∀ᵐ ω ∂P, Survives (F j ω) →
      Tendsto (fun t : ℝ ↦ Real.exp (-(η * t)) * (popSize (F j ω) t : ℝ)) atTop
        (𝓝 (famLimit F η j ω))) :
    ∀ᵐ ω ∂P, ∀ j, (mark (F j ω) = true ↔ Survives (F j ω)) ∧
      limitSize η (F j ω) = famLimit F η j ω ∧
        (mark (F j ω) = false → limitSize η (F j ω) = 0) := by
  filter_upwards [ae_families PV hPV0 hb hν hF hLIM] with ω hω j
  obtain ⟨h1, h2, h3⟩ := hω j
  have h4 := mark_eq_true_iff_survives h1
  have h5 := limitSize_eq h2
  refine ⟨h4, h5, fun h6 ↦ ?_⟩
  rw [h5]
  exact h3 fun hs ↦ by simp [h4.2 hs] at h6

-- The law of the limit of a family on survival.
private lemma measure_mark_and_limitSize (hPV0 : PV {0} = 0) [IsProbabilityMeasure P]
    (hF : ∀ i, HasLaw (F i) (measure PV hb hν) P)
    (hLIM : ∀ j, ∀ᵐ ω ∂P, Survives (F j ω) →
      Tendsto (fun t : ℝ ↦ Real.exp (-(η * t)) * (popSize (F j ω) t : ℝ)) atTop
        (𝓝 (famLimit F η j ω))) (hη : 0 < η) (hc : 0 < c)
    (hElaw : ∀ j, ∀ A : Set ℝ, MeasurableSet A →
      P.real ({ω | famLimit F η j ω ∈ A} ∩ {ω | Survives (F j ω)}) =
        (η / b) * (expMeasure c).real A) {A : Set ℝ} (hA : MeasurableSet A) :
    (measure PV hb hν) {ω | mark ω = true ∧ limitSize η ω ∈ A} =
      ENNReal.ofReal (η / b) * expMeasure c A := by
  have hE := isProbabilityMeasure_expMeasure hc
  have hms : MeasurableSet {ω : Sample | mark ω = true ∧ limitSize η ω ∈ A} :=
    (measurable_mark (measurableSet_singleton true)).inter (measurable_limitSize η hA)
  rw [← (hF 0).map_eq, Measure.map_apply_of_aemeasurable (hF 0).aemeasurable hms]
  have h1 : P (F 0 ⁻¹' {ω | mark ω = true ∧ limitSize η ω ∈ A}) =
      P ({ω | famLimit F η 0 ω ∈ A} ∩ {ω | Survives (F 0 ω)}) := by
    refine measure_congr ?_
    filter_upwards [ae_versions hPV0 hF hLIM] with ω hω
    obtain ⟨h2, h3, -⟩ := hω 0
    change (mark (F 0 ω) = true ∧ limitSize η (F 0 ω) ∈ A) ↔
      (famLimit F η 0 ω ∈ A ∧ Survives (F 0 ω))
    rw [h2, h3, and_comm]
  rw [h1, ← ofReal_measureReal, hElaw 0 A hA, ENNReal.ofReal_mul (div_pos hη hb).le,
    ofReal_measureReal]

private lemma measure_mark (hPV0 : PV {0} = 0) [IsProbabilityMeasure P]
    (hF : ∀ i, HasLaw (F i) (measure PV hb hν) P)
    (hLIM : ∀ j, ∀ᵐ ω ∂P, Survives (F j ω) →
      Tendsto (fun t : ℝ ↦ Real.exp (-(η * t)) * (popSize (F j ω) t : ℝ)) atTop
        (𝓝 (famLimit F η j ω))) (hη : 0 < η) (hc : 0 < c)
    (hElaw : ∀ j, ∀ A : Set ℝ, MeasurableSet A →
      P.real ({ω | famLimit F η j ω ∈ A} ∩ {ω | Survives (F j ω)}) =
        (η / b) * (expMeasure c).real A) :
    (measure PV hb hν) {ω | mark ω = true} = ENNReal.ofReal (η / b) := by
  have hE := isProbabilityMeasure_expMeasure hc
  have h := measure_mark_and_limitSize hPV0 hF hLIM hη hc hElaw MeasurableSet.univ
  simpa using h

-- The joint law of the survival marks and of the limits of the surviving families: they are
-- independent, the marks are i.i.d., and the limits are i.i.d. exponential of rate `c`.
private lemma hasLaw_marks_survLim (hPV0 : PV {0} = 0)
    (hF : ∀ i, HasLaw (F i) (measure PV hb hν) P) (hFind : iIndepFun F P)
    (hLIM : ∀ j, ∀ᵐ ω ∂P, Survives (F j ω) →
      Tendsto (fun t : ℝ ↦ Real.exp (-(η * t)) * (popSize (F j ω) t : ℝ)) atTop
        (𝓝 (famLimit F η j ω))) (hη : 0 < η) (hc : 0 < c)
    (hElaw : ∀ j, ∀ A : Set ℝ, MeasurableSet A →
      P.real ({ω | famLimit F η j ω ∈ A} ∩ {ω | Survives (F j ω)}) =
        (η / b) * (expMeasure c).real A) :
    (∀ᵐ ω ∂P, {j | mark (F j ω) = true}.Infinite ∧
      ∀ i, survIdx F i ω = markIndex (fun j ↦ mark (F j ω)) i ∧
        survLim F η i ω = limitSize η (F (markIndex (fun j ↦ mark (F j ω)) i) ω)) ∧
    HasLaw (fun ω ↦ ((fun j ↦ mark (F j ω)),
        fun i ↦ limitSize η (F (markIndex (fun j ↦ mark (F j ω)) i) ω)))
      ((Measure.infinitePi fun _ : ℕ ↦ (measure PV hb hν).map mark).prod
        (Measure.infinitePi fun _ : ℕ ↦ expMeasure c)) P := by
  have hP : IsProbabilityMeasure P := hFind.isProbabilityMeasure
  have hE := isProbabilityMeasure_expMeasure hc
  have hmark := measure_mark hPV0 hF hLIM hη hc hElaw
  have h0 : (measure PV hb hν) {ω | mark ω = true} ≠ 0 := by
    rw [hmark]
    exact (ENNReal.ofReal_pos.2 (div_pos hη hb)).ne'
  refine ⟨?_, hasLaw_marks_prod_markedTerms hF hFind measurable_mark (measurable_limitSize η) h0
    fun A hA ↦ by rw [hmark]; exact measure_mark_and_limitSize hPV0 hF hLIM hη hc hElaw hA⟩
  have hms : AEMeasurable (fun ω j ↦ mark (F j ω)) P :=
    aemeasurable_pi_iff.2 fun j ↦ measurable_mark.comp_aemeasurable (hF j).aemeasurable
  have hinf : ∀ᵐ ω ∂P, {n | mark (F n ω) = true}.Infinite := by
    have hmp : IsProbabilityMeasure ((measure PV hb hν).map mark) :=
      (Measure.isProbabilityMeasure_map_iff measurable_mark.aemeasurable).2 inferInstance
    have h1 : P.map (fun ω j ↦ mark (F j ω)) =
        Measure.infinitePi fun _ : ℕ ↦ (measure PV hb hν).map mark := by
      refine ((hFind.comp (fun _ ↦ mark) fun _ ↦ measurable_mark).hasLaw_infinitePi
        (fun j ↦ ⟨measurable_mark.comp_aemeasurable (hF j).aemeasurable, ?_⟩) hms).map_eq
      rw [← (hF j).map_eq, AEMeasurable.map_map_of_aemeasurable measurable_mark.aemeasurable
        (hF j).aemeasurable]
    refine ae_of_ae_map (p := fun x : ℕ → Bool ↦ {n | x n = true}.Infinite) hms ?_
    rw [h1]
    refine ae_infinite_marks ?_
    rw [Measure.map_apply measurable_mark (measurableSet_singleton true)]
    exact h0
  filter_upwards [ae_versions hPV0 hF hLIM, hinf] with ω hω hωinf
  refine ⟨hωinf, fun i ↦ ?_⟩
  have h2 := survIdx_eq_markIndex (fun j ↦ (hω j).1) hωinf i
  refine ⟨h2, ?_⟩
  rw [survLim, h2, (hω _).2.1]

-- If `A` is independent of `(M, V)` and `M` is independent of `V`, then `V` is independent of
-- `(A, M)`.
private lemma indepFun_prodMk_of_hasLaw_prod {X Y Z : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] [IsProbabilityMeasure P] {A : Ω → X} {M : Ω → Y}
    {V : Ω → Z} {β : Measure Y} {lam : Measure Z} [IsProbabilityMeasure β]
    [IsProbabilityMeasure lam]
    (hA : AEMeasurable A P) (hind : IndepFun A (fun ω ↦ (M ω, V ω)) P)
    (hlaw : HasLaw (fun ω ↦ (M ω, V ω)) (β.prod lam) P) :
    IndepFun V (fun ω ↦ (A ω, M ω)) P := by
  have hM : AEMeasurable M P := measurable_fst.comp_aemeasurable hlaw.aemeasurable
  have hV : AEMeasurable V P := measurable_snd.comp_aemeasurable hlaw.aemeasurable
  have h1 : P.map (fun ω ↦ (A ω, (M ω, V ω))) = (P.map A).prod (β.prod lam) := by
    rw [← hlaw.map_eq]
    exact hind.map_prod_eq_prod_map_map hA hlaw.aemeasurable
  have hassoc := (measurePreserving_prodAssoc (P.map A) β lam).symm
  have h2 : P.map (fun ω ↦ ((A ω, M ω), V ω)) = ((P.map A).prod β).prod lam := by
    rw [← hassoc.map_eq, ← h1, AEMeasurable.map_map_of_aemeasurable
      hassoc.measurable.aemeasurable (hA.prodMk hlaw.aemeasurable)]
    rfl
  refine IndepFun.symm ((indepFun_iff_map_prod_eq_prod_map_map (hA.prodMk hM) hV).2 ?_)
  have h3 : P.map (fun ω ↦ (A ω, M ω)) = (P.map A).prod β := by
    have h4 := congrArg (Measure.map Prod.fst) h2
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
      ((hA.prodMk hM).prodMk hV), Measure.map_fst_prod, measure_univ, one_smul] at h4
    exact h4
  have h5 : P.map V = lam := by
    have h4 := congrArg (Measure.map Prod.snd) hlaw.map_eq
    rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hlaw.aemeasurable,
      Measure.map_snd_prod, measure_univ, one_smul] at h4
    exact h4
  rw [h2, h3, h5]

-- The limits of the surviving families are independent of the arrival times and of the survival
-- marks.
private lemma indepFun_limits (hc : 0 < c) (hTm : ∀ i, AEMeasurable (T i) P)
    (hFind : iIndepFun F P) (hTF : IndepFun (fun ω i ↦ T i ω) (fun ω i ↦ F i ω) P)
    (hlaw : HasLaw (fun ω ↦ ((fun j ↦ mark (F j ω)),
        fun i ↦ limitSize η (F (markIndex (fun j ↦ mark (F j ω)) i) ω)))
      ((Measure.infinitePi fun _ : ℕ ↦ (measure PV hb hν).map mark).prod
        (Measure.infinitePi fun _ : ℕ ↦ expMeasure c)) P) :
    IndepFun (fun ω i ↦ limitSize η (F (markIndex (fun j ↦ mark (F j ω)) i) ω))
      (fun ω ↦ ((fun i ↦ T i ω), fun j ↦ mark (F j ω))) P := by
  have hP : IsProbabilityMeasure P := hFind.isProbabilityMeasure
  have hE := isProbabilityMeasure_expMeasure hc
  have hmp : IsProbabilityMeasure ((measure PV hb hν).map mark) :=
    (Measure.isProbabilityMeasure_map_iff measurable_mark.aemeasurable).2 inferInstance
  exact indepFun_prodMk_of_hasLaw_prod (aemeasurable_pi_iff.2 hTm)
    (hTF.comp measurable_id
      (measurable_marks_prodMk_markedTerms measurable_mark (measurable_limitSize η))) hlaw

-- A Poisson process stays one when it is changed on a null set.
private lemma isPoissonProcess_congr {N N' : ℝ≥0 → Ω → ℕ} {r : ℝ≥0}
    (hN : IsPoissonProcess N r P) (h : ∀ᵐ ω ∂P, ∀ t, N t ω = N' t ω) :
    IsPoissonProcess N' r P := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [hN.ae_zero, h] with ω h1 h2
    rw [← h2, h1]
  · filter_upwards [hN.ae_monotone, h] with ω h1 h2
    simpa only [h2] using h1
  · intro n t ht
    refine (hN.hasIndepIncrements n t ht).congr fun i ↦ ?_
    filter_upwards [h] with ω h2
    rw [h2, h2]
  · intro s t hst
    refine (hN.hasLaw_sub hst).congr ?_
    filter_upwards [h] with ω h2
    rw [h2, h2]

-- The surviving families arrive at the points of a Poisson process of rate `θ η / b`.
private lemma isPoissonProcess_thinning_survMark (hPV0 : PV {0} = 0) (hθ : 0 < θ)
    (hT : ∀ i, HasLaw (T i) (expMeasure θ) P) (hTind : iIndepFun T P)
    (hF : ∀ i, HasLaw (F i) (measure PV hb hν) P) (hFind : iIndepFun F P)
    (hTF : IndepFun (fun ω i ↦ T i ω) (fun ω i ↦ F i ω) P)
    (hLIM : ∀ j, ∀ᵐ ω ∂P, Survives (F j ω) →
      Tendsto (fun t : ℝ ↦ Real.exp (-(η * t)) * (popSize (F j ω) t : ℝ)) atTop
        (𝓝 (famLimit F η j ω))) (hη : 0 < η) (hc : 0 < c)
    (hElaw : ∀ j, ∀ A : Set ℝ, MeasurableSet A →
      P.real ({ω | famLimit F η j ω ∈ A} ∩ {ω | Survives (F j ω)}) =
        (η / b) * (expMeasure c).real A) {r : ℝ≥0} (hr : (r : ℝ) = θ * η / b) :
    IsPoissonProcess (PoissonProcess.thinning (PoissonProcess.count T) (survMark F)) r P := by
  obtain ⟨θ', rfl⟩ : ∃ θ' : ℝ≥0, (θ' : ℝ) = θ := ⟨⟨θ, hθ.le⟩, rfl⟩
  have hP : IsProbabilityMeasure P := hFind.isProbabilityMeasure
  have hmark := measure_mark hPV0 hF hLIM hη hc hElaw
  have hms : MeasurableSet {ω : Sample | mark ω = true} :=
    measurable_mark (measurableSet_singleton true)
  -- Measurable marks that agree with the survival marks almost surely.
  set G : ℕ → Ω → Bool := fun j ↦ ((measurable_mark.comp_aemeasurable (hF j).aemeasurable).mk
    fun ω ↦ mark (F j ω)) with hG
  have hGm : ∀ j, Measurable (G j) := fun j ↦ AEMeasurable.measurable_mk _
  have hGae : ∀ j, (fun ω ↦ mark (F j ω)) =ᵐ[P] G j := fun j ↦ AEMeasurable.ae_eq_mk _
  have hGp : ∀ j, P.real {ω | G j ω = true} = ((η / b).toNNReal : ℝ≥0) := by
    intro j
    have h1 : P {ω | G j ω = true} = P (F j ⁻¹' {ω | mark ω = true}) := by
      refine measure_congr ?_
      filter_upwards [hGae j] with ω hω
      change G j ω = true ↔ mark (F j ω) = true
      rw [← hω]
    rw [measureReal_def, h1, ← Measure.map_apply_of_aemeasurable (hF j).aemeasurable hms,
      (hF j).map_eq, hmark]
    rfl
  have hGind : iIndepFun G P :=
    (hFind.comp (fun _ ↦ mark) fun _ ↦ measurable_mark).congr hGae
  have hNG : IndepFun (fun ω t ↦ PoissonProcess.count T t ω) (fun ω j ↦ G j ω) P := by
    have hm1 : Measurable fun (x : ℕ → ℝ) (t : ℝ≥0) ↦
        PoissonProcess.count (fun i (x : ℕ → ℝ) ↦ x i) t x :=
      measurable_pi_iff.2 fun t ↦
        PoissonProcess.measurable_count (fun i ↦ measurable_pi_apply i) t
    have hm2 : Measurable fun (y : ℕ → Sample) (j : ℕ) ↦ mark (y j) :=
      measurable_pi_iff.2 fun j ↦ measurable_mark.comp (measurable_pi_apply j)
    refine (hTF.comp hm1 hm2).congr (ae_of_all _ fun ω ↦ rfl) ?_
    filter_upwards [ae_all_iff.2 hGae] with ω hω
    exact funext hω
  have hle : (η / b).toNNReal ≤ 1 := by
    rw [← NNReal.coe_le_coe, ← hGp 0]
    exact measureReal_le_one
  have hthin := (PoissonProcess.isPoissonProcess_count (r := θ') hθ hT hTind).thinning hle
    hGm hGp hGind hNG
  have hrate : (η / b).toNNReal * θ' = r := by
    refine NNReal.eq ?_
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (div_pos hη hb).le, hr]
    ring
  rw [hrate] at hthin
  refine isPoissonProcess_congr hthin ?_
  filter_upwards [ae_all_iff.2 hGae, ae_versions hPV0 hF hLIM] with ω h1 h2 t
  unfold PoissonProcess.thinning
  congr 1
  refine Finset.filter_congr fun j _ ↦ ?_
  rw [← h1 j, (h2 j).1]
  simp [survMark]

/-! ### The law of the limit of the total population -/

-- The Laplace transform of the limit of a family.
private lemma integral_exp_neg_mul_limitSize (hPV0 : PV {0} = 0) [IsProbabilityMeasure P]
    (hF : ∀ i, HasLaw (F i) (measure PV hb hν) P)
    (hLIM : ∀ j, ∀ᵐ ω ∂P, Survives (F j ω) →
      Tendsto (fun t : ℝ ↦ Real.exp (-(η * t)) * (popSize (F j ω) t : ℝ)) atTop
        (𝓝 (famLimit F η j ω))) (hη : 0 < η) (hc : 0 < c)
    (hElaw : ∀ j, ∀ A : Set ℝ, MeasurableSet A →
      P.real ({ω | famLimit F η j ω ∈ A} ∩ {ω | Survives (F j ω)}) =
        (η / b) * (expMeasure c).real A) {y : ℝ} (hy : 0 ≤ y) :
    ∫ ω, Real.exp (-(y * limitSize η ω)) ∂(measure PV hb hν) = 1 - η / b * (y / (c + y)) := by
  have hE := isProbabilityMeasure_expMeasure hc
  set μ := measure PV hb hν with hμ
  set S : Set Sample := {ω | mark ω = true} with hS
  have hSm : MeasurableSet S := measurable_mark (measurableSet_singleton true)
  have hmark : μ S = ENNReal.ofReal (η / b) := measure_mark hPV0 hF hLIM hη hc hElaw
  have hfm : Measurable fun z : ℝ ↦ Real.exp (-(y * z)) := by fun_prop
  have hint : Integrable (fun ω ↦ Real.exp (-(y * limitSize η ω))) μ := by
    refine Integrable.of_bound (hfm.comp (measurable_limitSize η)).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hy (limitSize_nonneg η ω)))
  -- On survival the limit is exponential.
  have h1 : (μ.restrict S).map (limitSize η) = ENNReal.ofReal (η / b) • expMeasure c := by
    ext A hA
    rw [Measure.map_apply (measurable_limitSize η) hA,
      Measure.restrict_apply (measurable_limitSize η hA), inter_comm, smul_apply, smul_eq_mul]
    exact measure_mark_and_limitSize hPV0 hF hLIM hη hc hElaw hA
  have h2 : ∫ ω in S, Real.exp (-(y * limitSize η ω)) ∂μ = η / b * (c / (c + y)) := by
    have h3 := integral_map (μ := μ.restrict S) (measurable_limitSize η).aemeasurable
      (f := fun z ↦ Real.exp (-(y * z))) hfm.aestronglyMeasurable
    rw [← h3, h1, integral_smul_measure, ENNReal.toReal_ofReal (div_pos hη hb).le, smul_eq_mul]
    congr 1
    have h4 := mgf_gammaMeasure_of_lt (a := 1) one_pos hc (t := -y) (by linarith)
    rw [Real.rpow_one, sub_neg_eq_add] at h4
    rw [← h4, mgf, expMeasure]
    simp only [id_eq, neg_mul]
  -- On extinction the limit vanishes.
  have hzero : ∀ᵐ ω ∂μ, mark ω = false → limitSize η ω = 0 := by
    have hms : MeasurableSet {ω : Sample | mark ω = false → limitSize η ω = 0} := by
      have h3 : {ω : Sample | mark ω = false → limitSize η ω = 0} =
          S ∪ limitSize η ⁻¹' {0} := by
        ext ω
        cases h4 : mark ω <;> simp [hS, h4]
      rw [h3]
      exact hSm.union (measurable_limitSize η (measurableSet_singleton 0))
    rw [← (hF 0).map_eq, ae_map_iff (hF 0).aemeasurable hms]
    filter_upwards [ae_versions hPV0 hF hLIM] with ω hω using (hω 0).2.2
  have h5 : ∫ ω in Sᶜ, Real.exp (-(y * limitSize η ω)) ∂μ = 1 - η / b := by
    have h6 : ∫ ω in Sᶜ, Real.exp (-(y * limitSize η ω)) ∂μ = ∫ _ in Sᶜ, (1 : ℝ) ∂μ := by
      refine setIntegral_congr_ae hSm.compl ?_
      filter_upwards [hzero] with ω hω hωS
      rw [hω (by simpa [hS] using hωS), mul_zero, neg_zero, Real.exp_zero]
    rw [h6, setIntegral_const, smul_eq_mul, mul_one, probReal_compl_eq_one_sub hSm,
      measureReal_def, hmark, ENNReal.toReal_ofReal (div_pos hη hb).le]
  rw [← integral_add_compl hSm hint, h2, h5]
  have : c + y ≠ 0 := by positivity
  field_simp
  ring

-- `∫_0^t η x e^{-η s} / (c + x e^{-η s}) ds = log (c + x) - log (c + x e^{-η t})`.
private lemma integral_logistic (hc : 0 < c) {x : ℝ} (hx : 0 ≤ x) (η t : ℝ) :
    ∫ s in (0 : ℝ)..t, η * (x * Real.exp (-(η * s)) / (c + x * Real.exp (-(η * s)))) =
      Real.log (c + x) - Real.log (c + x * Real.exp (-(η * t))) := by
  have hpos : ∀ s : ℝ, 0 < c + x * Real.exp (-(η * s)) := fun s ↦ by positivity
  have hderiv : ∀ s ∈ uIcc 0 t, HasDerivAt
      (fun s ↦ -Real.log (c + x * Real.exp (-(η * s))))
      (η * (x * Real.exp (-(η * s)) / (c + x * Real.exp (-(η * s))))) s := by
    intro s _
    have h1 : HasDerivAt (fun s : ℝ ↦ -(η * s)) (-(η * 1)) s :=
      ((hasDerivAt_id' s).const_mul η).fun_neg
    have h2 := ((h1.exp.const_mul x).const_add c).log (hpos s).ne'
    convert h2.fun_neg using 1
    ring
  have hcont : Continuous fun s : ℝ ↦
      η * (x * Real.exp (-(η * s)) / (c + x * Real.exp (-(η * s)))) :=
    continuous_const.mul (Continuous.div (by fun_prop) (by fun_prop) fun s ↦ (hpos s).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  simp
  ring

-- The Gamma law of the limit of the total population: the sum of the limits of the families, each
-- discounted to its immigration time, has the law `Γ(θ / b, c)`.
private lemma hasLaw_tsum_famLimit (hPV0 : PV {0} = 0) (hθ : 0 < θ)
    (hT : ∀ i, HasLaw (T i) (expMeasure θ) P) (hTind : iIndepFun T P)
    (hF : ∀ i, HasLaw (F i) (measure PV hb hν) P) (hFind : iIndepFun F P)
    (hTF : IndepFun (fun ω i ↦ T i ω) (fun ω i ↦ F i ω) P)
    (hLIM : ∀ j, ∀ᵐ ω ∂P, Survives (F j ω) →
      Tendsto (fun t : ℝ ↦ Real.exp (-(η * t)) * (popSize (F j ω) t : ℝ)) atTop
        (𝓝 (famLimit F η j ω))) (hη : 0 < η) (hc : 0 < c)
    (hElaw : ∀ j, ∀ A : Set ℝ, MeasurableSet A →
      P.real ({ω | famLimit F η j ω ∈ A} ∩ {ω | Survives (F j ω)}) =
        (η / b) * (expMeasure c).real A)
    (hsum : ∀ᵐ ω ∂P, Summable fun i ↦
      Real.exp (-(η * PoissonProcess.arrivalTime T (i + 1) ω)) * famLimit F η i ω) :
    HasLaw (fun ω ↦ ∑' i, Real.exp (-(η * PoissonProcess.arrivalTime T (i + 1) ω)) *
      famLimit F η i ω) (gammaMeasure (θ / b) c) P := by
  obtain ⟨θ', rfl⟩ : ∃ θ' : ℝ≥0, (θ' : ℝ) = θ := ⟨⟨θ, hθ.le⟩, rfl⟩
  have hP : IsProbabilityMeasure P := hFind.isProbabilityMeasure
  have hθb : 0 < (θ' : ℝ) / b := div_pos hθ hb
  have hΓ := isProbabilityMeasure_gammaMeasure hθb hc
  set S : ℕ → Ω → ℝ := fun i ω ↦ PoissonProcess.arrivalTime T (i + 1) ω with hS
  have hSm : ∀ i, AEMeasurable (S i) P := fun i ↦
    (PoissonProcess.hasLaw_arrivalTime (r := θ') hθ hT hTind i).aemeasurable
  set J : Ω → ℝ := fun ω ↦ ∑' i, Real.exp (-(η * S i ω)) * famLimit F η i ω with hJ
  have hver := ae_versions hPV0 hF hLIM
  -- The partial sums, through the measurable versions.
  have hpart : ∀ᵐ ω ∂P, Tendsto (fun n ↦ ∑ i ∈ Finset.range n,
      Real.exp (-(η * S i ω)) * limitSize η (F i ω)) atTop (𝓝 (J ω)) := by
    filter_upwards [hsum, hver] with ω h1 h2
    have h3 := h1.hasSum.tendsto_sum_nat
    refine h3.congr fun n ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(h2 i).2.1]
  have hJm : AEMeasurable J P := by
    refine aemeasurable_of_tendsto_metrizable_ae atTop (fun n ↦ ?_) hpart
    refine Finset.aemeasurable_fun_sum _ fun i _ ↦ ?_
    exact (Real.measurable_exp.comp_aemeasurable ((hSm i).const_mul η).neg).mul
      ((measurable_limitSize η).comp_aemeasurable (hF i).aemeasurable)
  have hJ0 : ∀ᵐ ω ∂P, 0 ≤ J ω := by
    filter_upwards [hpart] with ω h1
    exact ge_of_tendsto' h1 fun n ↦ Finset.sum_nonneg fun i _ ↦
      mul_nonneg (Real.exp_pos _).le (limitSize_nonneg η _)
  refine ⟨hJm, ?_⟩
  have hJP : IsProbabilityMeasure (P.map J) := (Measure.isProbabilityMeasure_map_iff hJm).2 hP
  refine MeasureTheory.ext_of_forall_integral_exp_neg_natCast_mul_eq ?_ ?_ fun n ↦ ?_
  · rw [Measure.map_apply_of_aemeasurable hJm measurableSet_Iio]
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hJ0)
    simpa using hω
  · refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.1 (ae_nonneg_gammaMeasure (θ' / b) c))
    simpa using hx
  -- The Laplace transform of the sum over the families that immigrated by time `m`.
  set x : ℝ := (n : ℝ) with hx
  have hx0 : 0 ≤ x := n.cast_nonneg
  have hg : Measurable (Function.uncurry fun (s : ℝ) (ω : Sample) ↦
      Real.exp (-(x * Real.exp (-(η * s)) * limitSize η ω))) :=
    Real.measurable_exp.comp ((measurable_const.mul (Real.measurable_exp.comp
      (measurable_const.mul measurable_fst).neg)).mul
        ((measurable_limitSize η).comp measurable_snd)).neg
  have hfun : ∀ m : ℕ, ∫ ω, ∏ j ∈ Finset.range (PoissonProcess.count T (m : ℝ≥0) ω),
      Real.exp (-(x * Real.exp (-(η * S j ω)) * limitSize η (F j ω))) ∂P =
      Real.exp (-(θ' / b * (Real.log (c + x) - Real.log (c + x * Real.exp (-(η * m)))))) := by
    intro m
    have h1 := PoissonProcess.integral_prod_arrivalTime_mark (r := θ') hθ hT hTind hF hFind hTF
      hg (fun s ω ↦ (Real.exp_pos _).le) (fun s ω ↦ Real.exp_le_one_iff.2 (neg_nonpos.2
        (mul_nonneg (by positivity) (limitSize_nonneg η ω)))) (m : ℝ≥0)
    refine h1.trans ?_
    congr 2
    have h2 : ∀ s : ℝ, 1 - ∫ ω, Real.exp (-(x * Real.exp (-(η * s)) * limitSize η ω))
        ∂(measure PV hb hν) =
        b⁻¹ * (η * (x * Real.exp (-(η * s)) / (c + x * Real.exp (-(η * s))))) := by
      intro s
      rw [integral_exp_neg_mul_limitSize hPV0 hF hLIM hη hc hElaw (by positivity)]
      ring
    simp_rw [h2]
    rw [intervalIntegral.integral_const_mul, integral_logistic hc hx0]
    push_cast
    ring
  -- Let `m → ∞`.
  have hlim1 : Tendsto (fun m : ℕ ↦ ∫ ω, ∏ j ∈ Finset.range (PoissonProcess.count T (m : ℝ≥0) ω),
      Real.exp (-(x * Real.exp (-(η * S j ω)) * limitSize η (F j ω))) ∂P) atTop
      (𝓝 (∫ ω, Real.exp (-(x * J ω)) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) (fun m ↦ ?_)
      (integrable_const _) (fun m ↦ ae_of_all _ fun ω ↦ ?_) ?_
    · have h1 : ∀ ω, ∏ j ∈ Finset.range (PoissonProcess.count T (m : ℝ≥0) ω),
          Real.exp (-(x * Real.exp (-(η * S j ω)) * limitSize η (F j ω))) =
          Real.exp (-(x * ∑ j ∈ Finset.range (PoissonProcess.count T (m : ℝ≥0) ω),
            Real.exp (-(η * S j ω)) * limitSize η (F j ω))) := fun ω ↦ by
        rw [← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by ring)
      simp_rw [h1]
      have h2 : Measurable fun p : ℕ × (ℕ → ℝ) ↦ ∑ j ∈ Finset.range p.1, p.2 j :=
        measurable_from_prod_countable_right fun k ↦ by
          change Measurable fun y : ℕ → ℝ ↦ ∑ j ∈ Finset.range k, y j
          exact Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j
      have h3 : AEMeasurable (fun ω j ↦ Real.exp (-(η * S j ω)) * limitSize η (F j ω)) P :=
        aemeasurable_pi_iff.2 fun j ↦
          (Real.measurable_exp.comp_aemeasurable ((hSm j).const_mul η).neg).mul
            ((measurable_limitSize η).comp_aemeasurable (hF j).aemeasurable)
      exact (Real.measurable_exp.comp_aemeasurable ((h2.comp_aemeasurable
        ((PoissonProcess.hasLaw_count (r := θ') hθ hT hTind _).aemeasurable.prodMk
          h3)).const_mul x).neg).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Finset.prod_nonneg fun j _ ↦ (Real.exp_pos _).le)]
      exact Finset.prod_le_one₀ (fun j _ ↦ (Real.exp_pos _).le) fun j _ ↦
        Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (by positivity) (limitSize_nonneg η _)))
    · filter_upwards [hpart, PoissonProcess.ae_interarrival_pos (r := θ') hθ hT,
        PoissonProcess.ae_finite_arrivals (r := θ') hθ hT hTind] with ω h1 h2 h3
      have hcount : Tendsto (fun m : ℕ ↦ PoissonProcess.count T (m : ℝ≥0) ω) atTop atTop := by
        refine tendsto_atTop.2 fun k ↦ ?_
        obtain ⟨M, hM⟩ := exists_nat_ge (S k ω)
        filter_upwards [eventually_ge_atTop M] with m hm
        refine le_of_lt ((PoissonProcess.lt_count_iff (fun i ↦ (h2 i).le) (h3 _)).2 ?_)
        have : (M : ℝ) ≤ m := by exact_mod_cast hm
        simpa using hM.trans this
      have h4 := (Real.continuous_exp.tendsto _).comp ((h1.comp hcount).const_mul x).neg
      refine h4.congr fun m ↦ ?_
      simp only [Function.comp_apply]
      rw [← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by ring)
  have hlim2 : Tendsto (fun m : ℕ ↦ Real.exp (-(θ' / b * (Real.log (c + x) -
      Real.log (c + x * Real.exp (-(η * m))))))) atTop
      (𝓝 (Real.exp (-(θ' / b * (Real.log (c + x) - Real.log (c + x * 0)))))) := by
    refine (Real.continuous_exp.tendsto _).comp ((tendsto_const_nhds.sub ?_).const_mul _).neg
    refine (Real.continuousAt_log (by positivity)).tendsto.comp ?_
    refine tendsto_const_nhds.add (Tendsto.const_mul _ ?_)
    refine Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ?_)
    exact tendsto_natCast_atTop_atTop.const_mul_atTop hη
  simp_rw [hfun] at hlim1
  have h1 := tendsto_nhds_unique hlim1 hlim2
  have h2 := integral_map (μ := P) hJm (f := fun y ↦ Real.exp (-(x * y)))
    (by fun_prop : Continuous fun y : ℝ ↦ Real.exp (-(x * y))).aestronglyMeasurable
  have h3 := mgf_gammaMeasure_of_lt hθb hc (t := -x) (by linarith)
  rw [h2, h1]
  simp only [mgf, id_eq, neg_mul] at h3
  have h4 : Real.log (c / (c + x)) = Real.log c - Real.log (c + x) :=
    Real.log_div hc.ne' (by positivity)
  rw [h3, mul_zero, add_zero, sub_neg_eq_add, Real.rpow_def_of_pos (by positivity), h4]
  congr 1
  ring

end Laws

omit [MeasurableSpace Ω] in
-- The sum over all families, in which the extinct ones have limit `0`, is the sum over the
-- surviving families.
private lemma tsum_survivors {T : ℕ → Ω → ℝ} {F : ℕ → Ω → Sample} {η : ℝ} {ω : Ω} {x : ℕ → Bool}
    (hx : {j | x j = true}.Infinite) (hidx : ∀ i, survIdx F i ω = markIndex x i)
    (h0 : ∀ j, x j = false → famLimit F η j ω = 0)
    (hsum : Summable fun i ↦ Real.exp (-(η * PoissonProcess.arrivalTime T (i + 1) ω)) *
      famLimit F η i ω) :
    Summable (fun i ↦ Real.exp (-(η * survBirth T F i ω)) * survLim F η i ω) ∧
      ∑' i, Real.exp (-(η * survBirth T F i ω)) * survLim F η i ω =
        ∑' i, Real.exp (-(η * PoissonProcess.arrivalTime T (i + 1) ω)) * famLimit F η i ω := by
  have hinj : Function.Injective fun i ↦ survIdx F i ω := by
    rw [funext hidx]
    exact markIndex_injective hx
  refine ⟨hsum.comp_injective hinj, ?_⟩
  refine hinj.tsum_eq (f := fun i ↦ Real.exp (-(η * PoissonProcess.arrivalTime T (i + 1) ω)) *
    famLimit F η i ω) fun j hj ↦ ?_
  have h1 : x j = true := by
    by_contra h
    exact hj (by simp [h0 j (by simpa using h)])
  exact ⟨_, (hidx _).trans (markIndex_eq h1 rfl)⟩

end Domains.Biology.PopulationGenetics.SplittingTreeImmigration

namespace WantedExt.Biology.CMJImmigrationLawsWanted

open Domains.Biology.PopulationGenetics.SplittingTreeImmigration

-- `hPVinf`, `hψ`, `huniq`, `hc`, `hηb`, `hEXT`, `hWmono` and `hW1` belong to the statement; the
-- proof does not use them.
set_option linter.unusedVariables false in
/-- **Negative binomial and Gamma laws of a CMJ population with immigration.** Immigrants
arrive at the points of a Poisson process of rate `θ > 0` (i.i.d. exponential interarrival
times `T`), each founding an independent splitting tree (`F i`, of law `measure PV hb hν`
for a lifetime law `PV` on `ℝ≥0∞` and birth rate `b > 0`), independent of the immigration.
Write `Λ = b • PV` for the lifespan measure (the source's `Λ`), `ψ = laplaceExponent Λ`
with unique positive root `η` (the Malthusian parameter) and `c = ψ'(η) > 0`, and `W` for
its scale function (`IsScaleFunction`). Supercriticality is `1 < ∫⁻ r, r ∂Λ` (the source's
`m > 1`), stated with the lower Lebesgue integral so lifetime laws with infinite mean
(`m = ∞`) are included; the source assumes only finite mass of `Λ`. Assume that a single
family goes extinct with probability `1 - η / b` (`hEXT`), that on survival `e^{-η t} N_t`
converges almost surely (`hLIM`), and that its limit `E` satisfies
`P(E ∈ A, survival) = (η / b) Exp(c)(A)` (`hElaw`). These are the source's Proposition
2.1(i), taken here as hypotheses. With `I(t) = immTotal T F t` the total population at
time `t`, `T^{(i)} = survBirth T F i` the birth dates of the surviving families and
`E_i = survLim F η i` their Malthusian limits:

1. for every `t > 0`, `I(t)` is negative binomial with parameters `1 - W(t)^{-1}` and
  `θ / b`: `E[s^{I(t)}] = (W(t)^{-1} / (1 - s (1 - W(t)^{-1})))^{θ / b}` for `s ∈ [0, 1]`;
2. almost surely, `e^{-η t} I(t)` converges to `Σ_i e^{-η T^{(i)}} E_i =: I`, the `E_i` are
  i.i.d. copies of `E` independent of `(T^{(i)})`, and `I ~ Γ(θ / b, c)`; moreover the
  surviving-family births form a Poisson process of rate `θ η / b`.

The trees carry independent mutation data at an arbitrary rate `ν > 0`, which the
population counts do not read. `PV {∞} = 0`, `η < b` and `1 ≤ W` on `[0, ∞)` supply the
source's standing conditions (finite lifetimes, a survival probability below one, and the
scale function above its initial value `1`). Indices start at `0`, so the sum runs over
`i = 0, 1, …` rather than the source's `i ≥ 1`.

Source: Mathieu Richard, "Limit theorems for supercritical age-dependent branching
processes with neutral immigration", arXiv (2010), Section 2 (splitting trees, Proposition
2.1, Theorem 2.3), Sections 3–4 (spine decomposition, Lemmas 3.1–4.2),
https://doi.org/10.48550/arXiv.1007.5428. Published version: Advances in Applied
Probability 43(1) (2011), 276–300, https://doi.org/10.1239/aap/1300198523; locators above
refer to the arXiv version. -/
theorem cmj_immigration_negbinom_gamma
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (PV : Measure ℝ≥0∞) [IsProbabilityMeasure PV]
    (hPV0 : PV {0} = 0) (hPVinf : PV {∞} = 0)
    {b θ : ℝ} (hb : 0 < b) (hθ : 0 < θ)
    {ν : ℝ} (hν : 0 < ν)
    (T : ℕ → Ω → ℝ) (F : ℕ → Ω → Sample)
    (hT : ∀ i, HasLaw (T i) (expMeasure θ) P)
    (hTind : iIndepFun T P)
    (hF : ∀ i, HasLaw (F i) (measure PV hb hν) P)
    (hFind : iIndepFun F P)
    (hTF : IndepFun (fun ω i => T i ω) (fun ω i => F i ω) P)
    {η c : ℝ} (hη : 0 < η)
    (hψ : laplaceExponent (ENNReal.ofReal b • PV) η = 0)
    (huniq : ∀ x, 0 < x → laplaceExponent (ENNReal.ofReal b • PV) x = 0 → x = η)
    (hc : c = deriv (laplaceExponent (ENNReal.ofReal b • PV)) η) (hc0 : 0 < c)
    (hsuper : 1 < ∫⁻ r, r ∂(ENNReal.ofReal b • PV))
    (hηb : η < b)
    (hEXT : ∀ j, P.real {ω | ¬ Survives (F j ω)} = 1 - η / b)
    (hLIM : ∀ j, ∀ᵐ ω ∂P, Survives (F j ω) →
      Tendsto (fun t : ℝ => Real.exp (-(η * t)) * (popSize (F j ω) t : ℝ)) atTop
        (𝓝 (famLimit F η j ω)))
    (hElaw : ∀ j, ∀ A : Set ℝ, MeasurableSet A →
      P.real ({ω | famLimit F η j ω ∈ A} ∩ {ω | Survives (F j ω)}) =
        (η / b) * (expMeasure c).real A)
    {W : ℝ → ℝ} (hW : IsScaleFunction (ENNReal.ofReal b • PV) W)
    (hWmono : MonotoneOn W (Ici 0))
    (hW1 : ∀ t, 0 ≤ t → 1 ≤ W t) :
    (∀ t, 0 < t → ∀ s, s ∈ Icc (0 : ℝ) 1 →
      MathlibExt.Probability.pgf (immTotal T F t) P s =
        ((W t)⁻¹ / (1 - s * (1 - (W t)⁻¹))) ^ (θ / b)) ∧
    (∀ᵐ ω ∂P, Summable
        (fun i => Real.exp (-(η * survBirth T F i ω)) * survLim F η i ω) ∧
      Tendsto (fun t : ℝ => Real.exp (-(η * t)) * (immTotal T F t ω : ℝ)) atTop
        (𝓝 (∑' i, Real.exp (-(η * survBirth T F i ω)) * survLim F η i ω))) ∧
    (∀ i, HasLaw (survLim F η i) (expMeasure c) P) ∧
    iIndepFun (survLim F η) P ∧
    IndepFun (fun ω i => survLim F η i ω) (fun ω i => survBirth T F i ω) P ∧
    HasLaw (fun ω => ∑' i, Real.exp (-(η * survBirth T F i ω)) * survLim F η i ω)
      (gammaMeasure (θ / b) c) P ∧
    IsPoissonProcess (PoissonProcess.thinning (PoissonProcess.count T) (survMark F))
      ⟨θ * η / b, by positivity⟩ P := by
  have hE := isProbabilityMeasure_expMeasure hc0
  have hfam := ae_families PV hPV0 hb hν hF hLIM
  have hver := ae_versions hPV0 hF hLIM
  obtain ⟨hidx, hlaw⟩ := hasLaw_marks_survLim hPV0 hF hFind hLIM hη hc0 hElaw
  have hmp : IsProbabilityMeasure ((measure PV hb hν).map mark) :=
    (Measure.isProbabilityMeasure_map_iff measurable_mark.aemeasurable).2 inferInstance
  -- The convergence of the total population, over all the families.
  have hall : ∀ᵐ ω ∂P, Summable (fun i ↦
        Real.exp (-(η * PoissonProcess.arrivalTime T (i + 1) ω)) * famLimit F η i ω) ∧
      Tendsto (fun t : ℝ ↦ Real.exp (-(η * t)) * (immTotal T F t ω : ℝ)) atTop
        (𝓝 (∑' i, Real.exp (-(η * PoissonProcess.arrivalTime T (i + 1) ω)) *
          famLimit F η i ω)) := by
    have hmax : ∀ᵐ ω ∂P, ∀ j, maxSize η (F j ω) ≠ ∞ := by
      filter_upwards [hfam] with ω hω j
      exact maxSize_ne_top (hω j).1 hη (hω j).2.1
    filter_upwards [hfam, ae_summable_maxSize PV hPV0 hb hθ hν hη hsuper hT hTind hF hmax,
      PoissonProcess.ae_interarrival_pos (r := ⟨θ, hθ.le⟩) hθ hT,
      PoissonProcess.ae_finite_arrivals (r := ⟨θ, hθ.le⟩) hθ hT hTind] with ω h1 h2 h3 h4
    exact tendsto_immTotal hη h3 h4 (fun i ↦ (h1 i).1) (fun i ↦ (h1 i).2.1) h2
  -- The same sum over the surviving families.
  have hsurv : ∀ᵐ ω ∂P, Summable
        (fun i ↦ Real.exp (-(η * survBirth T F i ω)) * survLim F η i ω) ∧
      ∑' i, Real.exp (-(η * survBirth T F i ω)) * survLim F η i ω =
        ∑' i, Real.exp (-(η * PoissonProcess.arrivalTime T (i + 1) ω)) * famLimit F η i ω := by
    filter_upwards [hidx, hver, hall] with ω h1 h2 h3
    exact tsum_survivors h1.1 (fun i ↦ (h1.2 i).1)
      (fun j hj ↦ (h2 j).2.1 ▸ (h2 j).2.2 hj) h3.1
  have hlim : ∀ i, (fun ω ↦ limitSize η (F (markIndex (fun j ↦ mark (F j ω)) i) ω)) =ᵐ[P]
      survLim F η i := fun i ↦ by
    filter_upwards [hidx] with ω hω using (hω.2 i).2.symm
  have hseq : HasLaw (fun ω i ↦ limitSize η (F (markIndex (fun j ↦ mark (F j ω)) i) ω))
      (Measure.infinitePi fun _ : ℕ ↦ expMeasure c) P :=
    measurePreserving_snd.fun_comp_hasLaw hlaw
  have hcoord : ∀ i, HasLaw (fun ω ↦ limitSize η (F (markIndex (fun j ↦ mark (F j ω)) i) ω))
      (expMeasure c) P := fun i ↦
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ expMeasure c) i).fun_comp_hasLaw hseq
  refine ⟨fun t ht s hs ↦ pgf_immTotal PV hPV0 hb hθ hν hT hTind hF hFind hTF hW ht.le hs,
    ?_, fun i ↦ (hcoord i).congr (hlim i).symm, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hall, hsurv] with ω h1 h2
    exact ⟨h2.1, by rw [h2.2]; exact h1.2⟩
  · exact ((iIndepFun_iff_hasLaw_Pi_infinitePi hcoord hseq.aemeasurable).2 hseq).congr hlim
  · have hind := indepFun_limits hc0 (fun i ↦ (hT i).aemeasurable) hFind hTF hlaw
    -- The immigration times of the surviving families, from the arrival times and the marks.
    have hm : Measurable fun (p : (ℕ → ℝ) × (ℕ → Bool)) (i : ℕ) ↦
        PoissonProcess.arrivalTime (fun k (y : ℕ → ℝ) ↦ y k) (markIndex p.2 i + 1) p.1 := by
      refine measurable_pi_iff.2 fun i ↦ ?_
      have h1 : Measurable fun q : ℕ × (ℕ → ℝ) ↦
          PoissonProcess.arrivalTime (fun k (y : ℕ → ℝ) ↦ y k) (q.1 + 1) q.2 :=
        measurable_from_prod_countable_right fun n ↦
          PoissonProcess.measurable_arrivalTime (fun k ↦ measurable_pi_apply k) (n + 1)
      exact h1.comp (((measurable_markIndex i).comp measurable_snd).prodMk measurable_fst)
    refine (hind.comp measurable_id hm).congr ?_ ?_
    · filter_upwards [hidx] with ω hω
      exact funext fun i ↦ (hω.2 i).2.symm
    · filter_upwards [hidx] with ω hω
      refine funext fun i ↦ ?_
      rw [survBirth, (hω.2 i).1]
      rfl
  · refine (hasLaw_tsum_famLimit hPV0 hθ hT hTind hF hFind hTF hLIM hη hc0 hElaw
      (hall.mono fun ω h ↦ h.1)).congr ?_
    filter_upwards [hsurv] with ω h using h.2
  · exact isPoissonProcess_thinning_survMark hPV0 hθ hT hTind hF hFind hTF hLIM hη hc0 hElaw rfl

end WantedExt.Biology.CMJImmigrationLawsWanted
