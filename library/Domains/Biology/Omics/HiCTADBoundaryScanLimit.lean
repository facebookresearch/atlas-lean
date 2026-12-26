/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.HiCTADBoundaryScan
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Covariance
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# Fixed-boundary Gaussian limit for the Hi-C scan

Let the measurable entries on a probability space be independent, identically distributed and
square integrable with positive variance, and let `m n / n` tend to `t ∈ (0, 1)`. The scan with
that null variance converges in law to `limitScan W t` for a centered Gaussian field on a second
probability space, indexed by measurable subsets of the unit triangle, with intersection-area
covariance and first-domain and row-union paths continuous on `[0, 1]` for every outcome.

## References

* [H. Xing, Y. Wu, M. Q. Zhang and Y. Chen, *Deciphering hierarchical organization of topologically
  associated domains through change-point testing* (Methods, Theorem 2)][xing2021deciphering]
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open Domains.Biology.Omics.HiCTADBoundaryScan

namespace WantedExt.Biology.HiCTADBoundaryScanWanted

private lemma first_meas (t : ℝ) : MeasurableSet (limitFirstDomain t) :=
  (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const))

private lemma first_area {t : ℝ} (ht : 0 ≤ t) :
    volume.real (limitFirstDomain t) = t ^ 2 / 2 := by
  classical
  have hslice (x : ℝ) : volume (Prod.mk x ⁻¹' limitFirstDomain t) =
      (Icc 0 t).indicator (fun z => ENNReal.ofReal (t - z)) x := by
    by_cases hx : x ∈ Icc 0 t
    · rw [indicator_of_mem hx]
      have he : Prod.mk x ⁻¹' limitFirstDomain t = Icc x t := by
        ext y
        simp [limitFirstDomain, hx.1]
      rw [he, Real.volume_Icc]
    · rw [indicator_of_notMem hx]
      have he : Prod.mk x ⁻¹' limitFirstDomain t = ∅ := by
        ext y
        simp only [mem_preimage, limitFirstDomain, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun h => hx ⟨h.1, h.2.1.trans h.2.2⟩
      simp [he]
  have hf : IntegrableOn (fun x : ℝ => t - x) (Icc 0 t) :=
    (continuous_const.sub continuous_id).continuousOn.integrableOn_Icc
  rw [Measure.real, Measure.volume_eq_prod, Measure.prod_apply (first_meas t)]
  simp_rw [hslice]
  rw [lintegral_indicator measurableSet_Icc, ← integral_eq_lintegral_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Icc).mono fun x hx => sub_nonneg.mpr hx.2)
    hf.aestronglyMeasurable,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht]
  rw [intervalIntegral.integral_sub (f := fun _ : ℝ => t) (g := fun x : ℝ => x)
    (continuous_const.intervalIntegrable ..) (continuous_id.intervalIntegrable ..),
    intervalIntegral.integral_const, integral_id]
  simp [smul_eq_mul]
  ring

private lemma cross_eq (t : ℝ) : limitCrossRect t = Ico 0 t ×ˢ Ioc t 1 := by
  ext ⟨x, y⟩
  change ((0 ≤ x ∧ x ≤ y ∧ y ≤ 1) ∧ ¬(0 ≤ x ∧ x ≤ y ∧ y ≤ t)) ∧
    ¬(t ≤ x ∧ x ≤ y ∧ y ≤ 1) ↔ (0 ≤ x ∧ x < t) ∧ t < y ∧ y ≤ 1
  constructor
  · rintro ⟨⟨⟨hx, hxy, hy⟩, ha⟩, hb⟩
    exact ⟨⟨hx, lt_of_not_ge fun h => hb ⟨h, hxy, hy⟩⟩,
      lt_of_not_ge fun h => ha ⟨hx, hxy, h⟩, hy⟩
  · rintro ⟨⟨hx, hxt⟩, hty, hy⟩
    exact ⟨⟨⟨hx, (hxt.trans hty).le, hy⟩, fun h => hty.not_ge h.2.2⟩, fun h => hxt.not_ge h.1⟩

private lemma rows_area {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) :
    volume.real (limitFirstDomain t ∪ limitCrossRect t) = t ^ 2 / 2 + t * (1 - t) := by
  have hsub : limitFirstDomain t ⊆ Icc 0 t ×ˢ Icc 0 t :=
    fun _ h => ⟨⟨h.1, h.2.1.trans h.2.2⟩, h.1.trans h.2.1, h.2.2⟩
  have hd : Disjoint (limitFirstDomain t) (limitCrossRect t) :=
    disjoint_left.mpr fun _ ha hc => hc.1.2 ha
  rw [measureReal_union hd ?_ ?_ ?_, first_area h₀, cross_eq, Measure.volume_eq_prod,
    measureReal_prod_prod,
    Real.volume_real_Ico, Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr h₁), sub_zero,
    max_eq_left h₀]
  · rw [cross_eq]; exact measurableSet_Ico.prod measurableSet_Ioc
  · exact ne_top_of_le_ne_top (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
      (measure_mono hsub)
  · rw [cross_eq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ioc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

private lemma block_clt {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {U : ℕ × ℕ → Ω → ℝ} (hu : ∀ p, Measurable (U p)) (hind : iIndepFun U P)
    (hid : ∀ p, IdentDistrib (U p) (U (1, 1)) P P)
    (hzero : ∫ ω, U (1, 1) ω ∂P = 0) (hone : ∫ ω, U (1, 1) ω ^ 2 ∂P = 1)
    (s : ℕ → Finset (ℕ × ℕ)) (hs : Tendsto (fun n => (s n).card) atTop atTop)
    {Z : Ω' → ℝ} (hz : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution (fun n ω => (Real.sqrt (s n).card)⁻¹ * ∑ p ∈ s n, U p ω)
      atTop Z (fun _ => P) P' := by
  refine ⟨fun n => (Finset.measurable_fun_sum _ fun p _ => hu p).const_mul _ |>.aemeasurable,
    hz.aemeasurable, ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun u => ?_⟩
  have hcf := (tendsto_charFun_inv_sqrt_mul_pow (hu (1, 1)).aemeasurable hzero hone u).comp hs
  simpa only [Measure.coe_toProbabilityMeasure, hz.map_eq, charFun_gaussianReal, NNReal.coe_one,
    Complex.ofReal_one, Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, one_mul, neg_div] using
    (show Tendsto (fun n => charFun (P.map (fun ω => (Real.sqrt (s n).card)⁻¹ *
      ∑ p ∈ s n, U p ω)) u) atTop (𝓝 (Complex.exp (-(u : ℂ) ^ 2 / 2))) from
      hcf.congr fun n => by
        rw [charFun_map_mul_comp (Finset.aemeasurable_fun_sum _ fun p _ => (hu p).aemeasurable),
          (hind.restrict _).charFun_map_fun_finsetSum_eq_prod (fun p _ => (hu p).aemeasurable)]
        simp [fun p => (hid p).map_eq])

private lemma scaled_block_clt {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {U : ℕ × ℕ → Ω → ℝ} (hu : ∀ p, Measurable (U p)) (hind : iIndepFun U P)
    (hid : ∀ p, IdentDistrib (U p) (U (1, 1)) P P)
    (hzero : ∫ ω, U (1, 1) ω ∂P = 0) (hone : ∫ ω, U (1, 1) ω ^ 2 ∂P = 1)
    (s : ℕ → Finset (ℕ × ℕ)) {a : ℝ} (ha : 0 < a)
    (hs : Tendsto (fun n => ((s n).card : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 a))
    {Z : Ω' → ℝ} (hz : HasLaw Z (gaussianReal 0 a.toNNReal) P') :
    TendstoInDistribution (fun n ω => (∑ p ∈ s n, U p ω) / n) atTop Z (fun _ => P) P' := by
  have hk : Tendsto (fun n => (s n).card) atTop atTop := by
    apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
    refine (hs.pos_mul_atTop ha (tendsto_pow_atTop (by decide : 2 ≠ 0) |>.comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    dsimp
    field_simp
  have hZ : HasLaw (fun ω => Z ω / Real.sqrt a) (gaussianReal 0 1) P' := by
    convert gaussianReal_div_const hz (Real.sqrt a) using 2
    · simp
    · ext
      simp [Real.sq_sqrt ha.le, ha.ne', ha.le]
  have hc := block_clt hu hind hid hzero hone s hk hZ
  have hscale : Tendsto (fun n => Real.sqrt (s n).card / n) atTop (𝓝 (Real.sqrt a)) := by
    simpa [Real.sqrt_div, Real.sqrt_sq] using hs.sqrt
  refine (hc.continuous_comp_prodMk_of_tendstoInMeasure_const (g := fun x : ℝ × ℝ => x.1 * x.2)
    (by fun_prop) (Y := fun n _ => Real.sqrt (s n).card / n)
    (tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (ae_of_all _ fun _ => hscale)) (fun _ => aemeasurable_const)).congr (fun n => ?_) ?_
  · apply ae_of_all
    intro ω
    dsimp
    by_cases he : s n = ∅
    · simp [he]
    · have hk' : (0 : ℝ) < (s n).card := by
        exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
      field_simp [ne_of_gt (Real.sqrt_pos.2 hk')]
  · exact ae_of_all _ fun ω => div_mul_cancel₀ _ (Real.sqrt_pos.2 ha).ne'

private lemma joint_limit {Ω Ω' E F : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace E] [PseudoMetricSpace E] [SecondCountableTopology E] [BorelSpace E]
    [MeasurableSpace F] [PseudoMetricSpace F] [SecondCountableTopology F] [BorelSpace F]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {A : ℕ → Ω → E} {B : ℕ → Ω → F} {A' : Ω' → E} {B' : Ω' → F}
    (ha : TendstoInDistribution A atTop A' (fun _ => P) Q)
    (hb : TendstoInDistribution B atTop B' (fun _ => P) Q)
    (h : ∀ n, IndepFun (A n) (B n) P) (h' : IndepFun A' B' Q) :
    TendstoInDistribution (fun n ω => (A n ω, B n ω)) atTop (fun ω => (A' ω, B' ω))
      (fun _ => P) Q := by
  refine ⟨fun n => (ha.forall_aemeasurable n).prodMk (hb.forall_aemeasurable n),
    ha.aemeasurable_limit.prodMk hb.aemeasurable_limit, ?_⟩
  have hprod := (ProbabilityMeasure.continuous_prod (α := E) (β := F)).continuousAt.tendsto.comp
    (ha.tendsto.prodMk_nhds hb.tendsto)
  simp only [fun n => (h n).map_prod_eq_prod_map_map (ha.forall_aemeasurable n)
    (hb.forall_aemeasurable n),
    h'.map_prod_eq_prod_map_map ha.aemeasurable_limit hb.aemeasurable_limit]
  exact hprod

private noncomputable def subsum {s t : Finset (ℕ × ℕ)} (h : s ⊆ t) (n : ℕ) (x : t → ℝ) : ℝ :=
  (∑ p : s, x ⟨p, h p.property⟩) / n

private lemma msubsum {s t : Finset (ℕ × ℕ)} (h : s ⊆ t) (n : ℕ) : Measurable (subsum h n) := by
  unfold subsum
  fun_prop

private lemma subsum_apply {Ω : Type*} {s t : Finset (ℕ × ℕ)} (h : s ⊆ t) (n : ℕ)
    (x : ℕ × ℕ → Ω → ℝ) (ω : Ω) :
    subsum h n (fun p => x p ω) = (∑ p ∈ s, x p ω) / n := by
  exact congrArg (· / (n : ℝ)) (Finset.sum_attach s (fun p => x p ω))

private lemma block_independence {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : ℕ × ℕ → Ω → ℝ} (hu : ∀ p, Measurable (U p)) (hind : iIndepFun U P)
    (s r b : Finset (ℕ × ℕ)) (hsr : Disjoint s r) (hb : Disjoint (s ∪ r) b) (n : ℕ) :
    let f := fun (k : Finset (ℕ × ℕ)) ω => (∑ p ∈ k, U p ω) / n
    IndepFun (f s) (f r) P ∧ IndepFun (fun ω => (f s ω, f r ω)) (f b) P := by
  dsimp only
  constructor
  · simpa only [Function.comp_def, subsum_apply] using
      (hind.indepFun_finset s r hsr hu).comp (msubsum (s := s) Finset.Subset.rfl n)
        (msubsum (s := r) Finset.Subset.rfl n)
  · simpa only [Function.comp_def, subsum_apply] using
      (hind.indepFun_finset (s ∪ r) b hb hu).comp
        ((msubsum (s := s) (t := s ∪ r) Finset.subset_union_left n).prodMk
          (msubsum Finset.subset_union_right n)) (msubsum (s := b) Finset.Subset.rfl n)

private abbrev Region := {D : Set (ℝ × ℝ) // MeasurableSet D ∧ D ⊆ limitTriangle}

private def regions (t : ℝ) (ht : t ≤ 1) : Fin 4 → Region :=
  let A : Region := ⟨limitFirstDomain t, first_meas t, fun _ h => ⟨h.1, h.2.1, h.2.2.trans ht⟩⟩
  let R : Region := ⟨limitCrossRect t, cross_eq t ▸ measurableSet_Ico.prod measurableSet_Ioc,
    fun _ h => h.1.1⟩
  ![⟨∅, MeasurableSet.empty, empty_subset _⟩, A,
    ⟨A.1 ∪ R.1, A.2.1.union R.2.1, union_subset A.2.2 R.2.2⟩,
    ⟨limitTriangle, first_meas 1, Subset.rfl⟩]

private lemma regions_mono {t : ℝ} (ht : t ≤ 1) : Monotone (fun i => (regions t ht i).1) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | exact Subset.rfl
    | exact empty_subset _
    | exact subset_union_left
    | exact (regions t ht _).2.2
    | contradiction

private lemma region_volumes {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    (fun i => volume.real (regions t hu i).1) =
      ![0, t ^ 2 / 2, t ^ 2 / 2 + t * (1 - t), 1 / 2] := by
  funext i
  fin_cases i
  · exact measureReal_empty
  · exact first_area ht
  · exact rows_area ht hu
  · change volume.real (limitFirstDomain 1) = 1 / 2
    simpa using first_area (show (0 : ℝ) ≤ 1 by norm_num)

private def incr {Ω : Type*} (F : Fin 4 → Ω → ℝ) (i : Fin 3) (ω : Ω) : ℝ :=
  F i.succ ω - F i.castSucc ω

private lemma increment_laws {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Fin 4 → Ω → ℝ} {v : Fin 4 → ℝ}
    (hf : IsGaussianProcess F P) (hm : ∀ i, ∫ ω, F i ω ∂P = 0)
    (hc : ∀ i j, covariance (F i) (F j) P = v (min i j)) :
    iIndepFun (incr F) P ∧ ∀ i, HasLaw (incr F i)
      (gaussianReal 0 (v i.succ - v i.castSucc).toNNReal) P := by
  have hl i := (hf.hasGaussianLaw_eval i).memLp_two
  have hc' i j : covariance (incr F i) (incr F j) P =
      v (min i.succ j.succ) - v (min i.succ j.castSucc) -
        v (min i.castSucc j.succ) + v (min i.castSucc j.castSucc) := by
    unfold incr
    rw [covariance_fun_sub_fun_sub (hl _) (hl _) (hl _) (hl _)]
    simp only [hc]
  constructor
  · apply (hf.hasGaussianLaw_increments (t := id)).iIndepFun_of_covariance_eq_zero
    intro i j hij
    change covariance (incr F i) (incr F j) P = 0
    rw [hc']
    rcases lt_or_gt_of_ne hij with h | h
    · have h' : i.succ ≤ j.castSucc := h
      simp [h', i.castSucc_le_succ.trans h',
        (i.castSucc_le_succ.trans h').trans j.castSucc_le_succ, h'.trans j.castSucc_le_succ]
    · have h' : j.succ ≤ i.castSucc := h
      simp [h', j.castSucc_le_succ.trans h',
        (j.castSucc_le_succ.trans h').trans i.castSucc_le_succ, h'.trans i.castSucc_le_succ]
  · intro i
    have hg : HasGaussianLaw (incr F i) P := hf.hasGaussianLaw_fun_sub
    refine ⟨hg.aemeasurable, ?_⟩
    rw [hg.map_eq_gaussianReal, ← covariance_self hg.aemeasurable, hc']
    have hm' : ∫ ω, incr F i ω ∂P = 0 := by
      unfold incr
      rw [integral_sub (hf.hasGaussianLaw_eval _).integrable (hf.hasGaussianLaw_eval _).integrable,
        hm, hm, sub_zero]
    simp [hm', min_eq_left i.castSucc_le_succ, min_eq_right i.castSucc_le_succ]

private lemma tendsto_card_secondDomain_div_sq {t : ℝ} {m : ℕ → ℕ} (ht : 0 < t) (hu : t < 1)
    (h : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 t)) :
    Tendsto (fun n => ((secondDomain n (m n)).card : ℝ) / (n : ℝ) ^ 2) atTop
      (𝓝 ((1 - t) ^ 2 / 2)) := by
  have hrem := (tendsto_const_nhds (x := (1 : ℝ))).sub h
  have he := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have htri := (hrem.mul (hrem.add he)).div_const 2
  rw [add_zero, ← sq] at htri
  refine htri.congr' ?_
  filter_upwards [eventually_bounds ht hu h] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn.1.trans hn.2
  rw [card_secondDomain hn.2.le]
  field_simp

private noncomputable def weights (a r N n : ℝ) : Fin 4 → ℝ :=
  ![a / r, r / N, (a * (1 - a / r) / (n ^ 2 / 2))⁻¹, (r * (1 - r / N) / (n ^ 2 / 2))⁻¹]

private noncomputable def scanWeights (n m : ℕ) :=
  weights (firstDomain n m).card (firstDomain n m ∪ crossRect n m).card (upperTriangle n).card n

private noncomputable def limitWeights (t : ℝ) : Fin 4 → ℝ :=
  ![t / (2 - t), t * (2 - t), (2 * t ^ 2 * (1 - t) / (2 - t))⁻¹,
    (t * (1 - t) ^ 2 * (2 - t))⁻¹]

private lemma weights_limit {t : ℝ} {m : ℕ → ℕ} (ht : 0 < t) (hu : t < 1)
    (h : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 t)) :
    Tendsto (fun n => scanWeights n (m n)) atTop (𝓝 (limitWeights t)) := by
  have h₁ : 0 < 1 - t := by linarith
  have h₂ : 0 < 2 - t := by linarith
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i
  · exact tendsto_firstShare ht hu h
  · exact tendsto_rowShare ht hu h
  · exact (tendsto_firstVarianceFactor ht hu h).inv₀ (by positivity)
  · exact (tendsto_rowVarianceFactor ht hu h).inv₀ (by positivity)

private abbrev Blocks := (ℝ × ℝ) × ℝ

private def contrast (p : Blocks × (Fin 4 → ℝ)) : ℝ :=
  let (z, w) := p
  let r := z.1.1 + z.1.2
  (z.1.1 - w 0 * r) ^ 2 * w 2 + (r - w 1 * (r + z.2)) ^ 2 * w 3

private lemma contrast_cont : Continuous contrast := by unfold contrast; fun_prop

private lemma normalized_score (x d : ℝ) {σ n : ℝ} (hσ : 0 < σ) (hn : 0 < n) :
    (x / σ / n) ^ 2 * (d / (n ^ 2 / 2))⁻¹ = 1 / (2 * σ ^ 2) * (x ^ 2 / d) := by
  by_cases hd : d = 0
  · simp [hd]
  · field_simp

private lemma center_contrast (x y a μ σ n : ℝ) {r : ℝ} (hr : r ≠ 0) :
    (x - a * μ) / σ / n - a / r * ((y - r * μ) / σ / n) = (x - a / r * y) / σ / n := by
  field_simp [hr]
  ring

private lemma contrast_eq_scan (x : ℕ × ℕ → ℝ) (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {n m : ℕ} (hm : 0 < m) (hmn : m < n) :
    let z := fun s : Finset (ℕ × ℕ) => (∑ p ∈ s, (x p - μ) / σ) / n
    contrast (((z (firstDomain n m), z (crossRect n m)), z (secondDomain n m)), scanWeights n m) =
      scanStatistic x n m (σ ^ 2) := by
  let A := firstDomain n m
  let R := crossRect n m
  let B := secondDomain n m
  let N := upperTriangle n
  have hr : ((A ∪ R).card : ℝ) ≠ 0 := by
    rw [card_firstDomain_union_crossRect, card_firstDomain hmn.le, card_crossRect hmn.le]
    have : (m : ℝ) < n := by exact_mod_cast hmn
    positivity
  have hn : (0 : ℝ) < n := by exact_mod_cast hm.trans hmn
  have hN : (N.card : ℝ) ≠ 0 := by rw [card_upperTriangle]; positivity
  let y (s : Finset (ℕ × ℕ)) := blockSum x s
  let z (s : Finset (ℕ × ℕ)) := (y s - s.card * μ) / σ / n
  have hsum s : (∑ p ∈ s, (x p - μ) / σ) / n = z s := by
    simp [z, y, blockSum, ← Finset.sum_div, Finset.sum_sub_distrib]
  simp only [hsum]
  change (z A - (A.card : ℝ) / (A ∪ R).card * (z A + z R)) ^ 2 * _ +
    (z A + z R - ((A ∪ R).card : ℝ) / N.card * (z A + z R + z B)) ^ 2 * _ = _
  have hrow : z A + z R = (y A + y R - (A ∪ R).card * μ) / σ / n := by
    rw [card_firstDomain_union_crossRect]; dsimp [z]; ring
  have htotal : z A + z R + z B = (y N - N.card * μ) / σ / n := by
    rw [show y N = y A + y R + y B from blockSum_upperTriangle x n m, card_upperTriangle_eq_add n m]
    dsimp [z]; ring
  rw [htotal, hrow, center_contrast _ _ _ _ _ _ hr, center_contrast _ _ _ _ _ _ hN]
  change _ ^ 2 * (_ / ((n : ℝ) ^ 2 / 2))⁻¹ + _ ^ 2 * (_ / ((n : ℝ) ^ 2 / 2))⁻¹ = _
  rw [normalized_score _ _ hσ hn, normalized_score _ _ hσ hn, ← mul_add]
  rfl

private noncomputable def areas (t : ℝ) : Fin 3 → ℝ := ![t ^ 2 / 2, t * (1 - t), (1 - t) ^ 2 / 2]

private lemma field_laws {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Set (ℝ × ℝ) → Ω → ℝ} (hW : IsGaussianProcess (fun D : Region => W D.1) P)
    (hm : ∀ D : Region, ∫ ω, W D.1 ω ∂P = 0)
    (hc : ∀ D E : Region, covariance (W D.1) (W E.1) P = volume.real (D.1 ∩ E.1))
    {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    let F := fun i => W (regions t hu i).1
    (∀ᵐ ω ∂P, F 0 ω = 0) ∧ iIndepFun (incr F) P ∧
      ∀ i, HasLaw (incr F i) (gaussianReal 0 (areas t i).toNNReal) P := by
  let D := regions t hu
  let F := fun i => W (D i).1
  let v : Fin 4 → ℝ := ![0, t ^ 2 / 2, t ^ 2 / 2 + t * (1 - t), 1 / 2]
  have hg : IsGaussianProcess F P := hW.comp_right D
  have mean i : ∫ ω, F i ω ∂P = 0 := hm (D i)
  have cov i j : covariance (F i) (F j) P = v (min i j) := by
    rw [hc (D i) (D j), ← show (fun i => volume.real (D i).1) = v from region_volumes ht hu]
    rcases le_total i j with h | h
    · rw [min_eq_left h, inter_eq_left.mpr (regions_mono hu h)]
    · rw [min_eq_right h, inter_eq_right.mpr (regions_mono hu h)]
  have hzero := ae_eq_integral_of_variance_eq_zero (hg.hasGaussianLaw_eval 0).memLp_two
    (show variance (F 0) P = 0 by rw [← covariance_self (hg.aemeasurable 0), cov]; rfl)
  obtain ⟨hi, hl⟩ := increment_laws hg mean cov
  refine ⟨by simpa only [mean] using hzero, hi, fun i => ?_⟩
  have hvol : v i.succ - v i.castSucc = areas t i := by
    fin_cases i <;> dsimp [v, areas] <;> ring
  simpa only [hvol] using hl i

private noncomputable def blockVector {Ω : Type*} (U : ℕ × ℕ → Ω → ℝ) (n m : ℕ) (ω : Ω) :
    Blocks :=
  let z := fun s : Finset (ℕ × ℕ) => (∑ p ∈ s, U p ω) / n
  ((z (firstDomain n m), z (crossRect n m)), z (secondDomain n m))

private lemma block_vector_clt {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {U : ℕ × ℕ → Ω → ℝ} (hu : ∀ p, Measurable (U p)) (hind : iIndepFun U P)
    (hid : ∀ p, IdentDistrib (U p) (U (1, 1)) P P)
    (hzero : ∫ ω, U (1, 1) ω ∂P = 0) (hone : ∫ ω, U (1, 1) ω ^ 2 ∂P = 1)
    {m : ℕ → ℕ} {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1)
    (hm : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 t))
    {G : Fin 3 → Ω' → ℝ} (hi : iIndepFun G P')
    (hl : ∀ i, HasLaw (G i) (gaussianReal 0 (areas t i).toNNReal) P') :
    TendstoInDistribution (fun n => blockVector U n (m n)) atTop
      (fun ω => ((G 0 ω, G 1 ω), G 2 ω)) (fun _ => P) P' := by
  have ht : 0 < 1 - t := sub_pos.mpr ht₁
  have ha := tendsto_card_firstDomain_div_sq ht₀ ht₁ hm
  have hr := tendsto_card_crossRect_div_sq ht₀ ht₁ hm
  have hb := tendsto_card_secondDomain_div_sq ht₀ ht₁ hm
  have ha' := scaled_block_clt hu hind hid hzero hone _ (by positivity) ha (hl 0)
  have hr' := scaled_block_clt hu hind hid hzero hone _ (by positivity) hr (hl 1)
  have hb' := scaled_block_clt hu hind hid hzero hone _ (by positivity) hb (hl 2)
  have hdis n := block_independence hu hind _ _ _ (disjoint_firstDomain_crossRect n (m n))
    (disjoint_union_secondDomain n (m n)) n
  exact joint_limit (joint_limit ha' hr' (fun n => (hdis n).1) (hi.indepFun (by decide))) hb'
    (fun n => (hdis n).2) (hi.indepFun_prodMk₀ (fun i => (hl i).aemeasurable) 0 1 2
      (by decide) (by decide))

private lemma fixed_boundary_limit
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {t : ℝ}
    (ht₀ : 0 < t) (ht₁ : t < 1) (X : ℕ × ℕ → Ω → ℝ) (hX : ∀ p, Measurable (X p))
    (hind : iIndepFun X P) (hident : ∀ p, IdentDistrib (X p) (X (1, 1)) P P)
    (hL2 : MemLp (X (1, 1)) 2 P) (hvar : 0 < variance (X (1, 1)) P)
    (m : ℕ → ℕ) (hm : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 t))
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (W : Set (ℝ × ℝ) → Ω' → ℝ)
    (hW : IsGaussianProcess
      (fun D : {D : Set (ℝ × ℝ) // MeasurableSet D ∧ D ⊆ limitTriangle} => W D.1) P')
    (hmean : ∀ D, MeasurableSet D → D ⊆ limitTriangle → ∫ ω, W D ω ∂P' = 0)
    (hcov : ∀ D D', MeasurableSet D → D ⊆ limitTriangle → MeasurableSet D' →
      D' ⊆ limitTriangle → covariance (W D) (W D') P' = volume.real (D ∩ D')) :
    TendstoInDistribution
      (fun n ω => scanStatistic (fun p => X p ω) n (m n) (variance (X (1, 1)) P))
      atTop (fun ω => limitScan (fun D => W D ω) t) (fun _ => P) P' := by
  let μ := ∫ ω, X (1, 1) ω ∂P
  let σ := Real.sqrt (variance (X (1, 1)) P)
  have hσ : 0 < σ := Real.sqrt_pos.mpr hvar
  have hσ₂ : σ ^ 2 = variance (X (1, 1)) P := Real.sq_sqrt hvar.le
  let U := fun p ω => (X p ω - μ) / σ
  have hU p : Measurable (U p) := ((hX p).sub_const μ).div_const σ
  have hi : iIndepFun U P := hind.comp (fun _ x => (x - μ) / σ) (by fun_prop)
  have hid p : IdentDistrib (U p) (U (1, 1)) P P :=
    (hident p).comp (u := fun x => (x - μ) / σ) (by fun_prop)
  have hu₀ : ∫ ω, U (1, 1) ω ∂P = 0 := by
    dsimp only [U]
    rw [integral_div, integral_sub (hL2.integrable (by norm_num)) (integrable_const _)]
    simp [μ]
  have hu₁ : ∫ ω, U (1, 1) ω ^ 2 ∂P = 1 := by
    simp only [U, div_pow, integral_div, μ, ← variance_eq_integral (hX _).aemeasurable,
      hσ₂, div_self hvar.ne']
  let F := fun i => W (regions t ht₁.le i).1
  obtain ⟨hF₀, hFi, hFl⟩ := field_laws hW (fun D => hmean D.1 D.2.1 D.2.2)
    (fun D E => hcov D.1 E.1 D.2.1 D.2.2 E.2.1 E.2.2) ht₀.le ht₁.le
  have hvec := block_vector_clt hU hi hid hu₀ hu₁ ht₀ ht₁ hm hFi hFl
  have hcomp := hvec.continuous_comp_prodMk_of_tendstoInMeasure_const contrast_cont
    (Y := fun n _ => scanWeights n (m n)) (tendstoInMeasure_of_tendsto_ae
      (fun _ => aestronglyMeasurable_const) (ae_of_all _ fun _ => weights_limit ht₀ ht₁ hm))
    (fun _ => aemeasurable_const)
  have he : (fun ω => contrast (((incr F 0 ω, incr F 1 ω), incr F 2 ω), limitWeights t))
      =ᵐ[P'] fun ω => limitScan (fun D => W D ω) t := by
    filter_upwards [hF₀] with ω hω
    change F 0 ω = 0 at hω
    change (F 1 ω - F 0 ω - t / (2 - t) * (F 1 ω - F 0 ω + (F 2 ω - F 1 ω))) ^ 2 * _ +
      (F 1 ω - F 0 ω + (F 2 ω - F 1 ω) - t * (2 - t) *
        (F 1 ω - F 0 ω + (F 2 ω - F 1 ω) + (F 3 ω - F 2 ω))) ^ 2 * _ = _
    rw [hω, sub_zero, show F 1 ω + (F 2 ω - F 1 ω) = F 2 ω by ring,
      show F 2 ω + (F 3 ω - F 2 ω) = F 3 ω by ring]
    unfold limitScan
    simp only [div_eq_mul_inv]
    rfl
  have h := hcomp.congr (fun _ => Filter.EventuallyEq.rfl) he
  refine ⟨fun n => ?_, h.aemeasurable_limit, h.tendsto.congr' ?_⟩
  · unfold scanStatistic blockSum
    fun_prop
  · filter_upwards [eventually_bounds ht₀ ht₁ hm] with n hn
    apply Subtype.ext
    apply Measure.map_congr
    exact ae_of_all _ fun ω => (contrast_eq_scan (fun p => X p ω) μ hσ hn.1 hn.2).trans
      (by rw [hσ₂])

-- The frozen statement retains `hcont₁` and `hcont₂`; the fixed-boundary proof needs neither.
set_option linter.unusedVariables false in
/-- **Gaussian-field limit of the scan statistic.** Let `P` be a probability measure and
`0 < t < 1`. Let `X (i, j)`, `(i, j) ∈ ℕ × ℕ`, be measurable, independent real counts, each
distributed as `X (1, 1)`, with `X (1, 1)` square integrable and of positive variance `σ₀²`, and
let the boundaries `m n` satisfy `m n / n → t`. Let `W` be a random set function under a
probability measure `P'` such that `(W D)`, over measurable `D ⊆ B`, is a Gaussian process with
mean `0` and covariance `Cov(W D, W D') = |D ∩ D'|`, and such that `s ↦ W Ã₁(s)` and
`s ↦ W (Ã₁(s) ∪ R̃(s))` are continuous on `[0, 1]` for every outcome. Then `Z_{m n}`, with null
variance `σ₀²`, converges in distribution to `g_t = limitScan W t`.

Source: H. Xing, Y. Wu, M. Q. Zhang and Y. Chen, BMC Bioinformatics 22 (2021), 183, Methods,
"Generalized likelihood-ratio test for change-points", Theorem 2, display of `g_t`. -/
public theorem tendstoInDistribution_scanStatistic_limitScan
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {t : ℝ}
    (ht₀ : 0 < t) (ht₁ : t < 1) (X : ℕ × ℕ → Ω → ℝ) (hX : ∀ p, Measurable (X p))
    (hind : iIndepFun X P) (hident : ∀ p, IdentDistrib (X p) (X (1, 1)) P P)
    (hL2 : MemLp (X (1, 1)) 2 P) (hvar : 0 < variance (X (1, 1)) P)
    (m : ℕ → ℕ) (hm : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 t))
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (W : Set (ℝ × ℝ) → Ω' → ℝ)
    (hW : IsGaussianProcess
      (fun D : {D : Set (ℝ × ℝ) // MeasurableSet D ∧ D ⊆ limitTriangle} => W D.1) P')
    (hmean : ∀ D, MeasurableSet D → D ⊆ limitTriangle → ∫ ω, W D ω ∂P' = 0)
    (hcov : ∀ D D', MeasurableSet D → D ⊆ limitTriangle → MeasurableSet D' →
      D' ⊆ limitTriangle → covariance (W D) (W D') P' = volume.real (D ∩ D'))
    (hcont₁ : ∀ ω, ContinuousOn (fun s => W (limitFirstDomain s) ω) (Set.Icc 0 1))
    (hcont₂ : ∀ ω, ContinuousOn (fun s => W (limitFirstDomain s ∪ limitCrossRect s) ω)
      (Set.Icc 0 1)) :
    TendstoInDistribution
      (fun n ω => scanStatistic (fun p => X p ω) n (m n) (variance (X (1, 1)) P))
      atTop (fun ω => limitScan (fun D => W D ω) t) (fun _ => P) P' :=
  fixed_boundary_limit P ht₀ ht₁ X hX hind hident hL2 hvar m hm P' W hW hmean hcov

attribute [nolint unusedArguments] tendstoInDistribution_scanStatistic_limitScan

end WantedExt.Biology.HiCTADBoundaryScanWanted
