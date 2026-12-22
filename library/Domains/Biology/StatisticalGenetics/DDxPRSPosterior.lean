/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.GenomicPrediction
public import Domains.Biology.StatisticalGenetics.LDScoreLiability
public import Mathlib.Probability.Kernel.Posterior
public import MathlibExt.Probability.Distributions.GaussianDensity
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# DDx-PRS posteriors for liability configurations

Analytical Gaussian likelihoods and clinical priors determine diagnostic probabilities.
The liability regions partition the population, clinical priors allocate mass within each
category, and the truncated Gaussian likelihoods determine the evidence and posterior kernels.

## Definitions

* `WantedExt.Biology.DDxPRSPosteriorWanted.configuration`
* `WantedExt.Biology.DDxPRSPosteriorWanted.liabilityRegion`
* `WantedExt.Biology.DDxPRSPosteriorWanted.jointVector`
* `WantedExt.Biology.DDxPRSPosteriorWanted.liabilities`
* `WantedExt.Biology.DDxPRSPosteriorWanted.scores`
* `WantedExt.Biology.DDxPRSPosteriorWanted.jointRegion`
* `WantedExt.Biology.DDxPRSPosteriorWanted.diagnosticRegion`
* `WantedExt.Biology.DDxPRSPosteriorWanted.configurationPrior`
* `WantedExt.Biology.DDxPRSPosteriorWanted.configurationLikelihood`
* `WantedExt.Biology.DDxPRSPosteriorWanted.evidence`
* `WantedExt.Biology.DDxPRSPosteriorWanted.configurationPosterior`
* `WantedExt.Biology.DDxPRSPosteriorWanted.diagnosticPosterior`
* `WantedExt.Biology.DDxPRSPosteriorWanted.liabilityScores`
* `WantedExt.Biology.DDxPRSPosteriorWanted.referenceCovariance`

## Main results

* `WantedExt.Biology.DDxPRSPosteriorWanted.ddx_prs_posterior` proves the configuration partition,
  prior allocation, Gaussian likelihood and evidence densities, almost-everywhere posterior
  identities, and normalization at positive finite evidence.

## Reference

W. J. Peyrot, G. Panagiotaropoulou, L. M. Olde Loohuis et al., "Distinguishing different
psychiatric disorders using DDx-PRS", Nature Genetics (2026),
https://doi.org/10.1038/s41588-026-02684-x, Results, "Overview of methods", Equation (1),
and Methods, "DDx-PRS method", steps 1–4 and Equation (2).
-/

@[expose] public section

namespace WantedExt.Biology.DDxPRSPosteriorWanted

open MeasureTheory ProbabilityTheory Matrix
open MathlibExt.Biology.StatisticalGenetics.LDScoreLiability
open MathlibExt.Biology.StatisticalGenetics.GenomicPrediction
open MathlibExt.Probability.FiniteProbability
open scoped ENNReal BigOperators

/-- Above-threshold statuses of the disorders, with equality assigned to the case side. -/
noncomputable def configuration {n : ℕ} (t : Fin n → ℝ)
    (l : EuclideanSpace ℝ (Fin n)) : Fin n → Bool :=
  fun k => decide (t k ≤ l k)

/-- The set of liability vectors `l` whose configuration under the thresholds `t` is `c`, that is,
`t k ≤ l k` exactly when `c k` is true. -/
def liabilityRegion {n : ℕ} (t : Fin n → ℝ) (c : Fin n → Bool) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {l | configuration t l = c}

/-- Assemble liabilities and liability-scale scores in a single Gaussian vector. -/
def jointVector {n : ℕ} (l s : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  WithLp.toLp 2 (Sum.elim (fun k => l k) (fun k => s k))

/-- The liability coordinates of a joint vector. -/
def liabilities {n : ℕ} (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun k => x (Sum.inl k))

/-- The score coordinates of a joint vector. -/
def scores {n : ℕ} (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun k => x (Sum.inr k))

/-- The set of joint vectors whose liability block lies in the liability region of `c` under the
thresholds `t`; the score block is unrestricted. -/
def jointRegion {n : ℕ} (t : Fin n → ℝ) (c : Fin n → Bool) :
    Set (EuclideanSpace ℝ (Fin n ⊕ Fin n)) :=
  liabilities ⁻¹' liabilityRegion t c

/-- The union of configurations assigned to a diagnostic category. -/
def diagnosticRegion {n : ℕ} {D : Type*} (t : Fin n → ℝ)
    (classify : (Fin n → Bool) → D) (d : D) :
    Set (EuclideanSpace ℝ (Fin n ⊕ Fin n)) :=
  {x | classify (configuration t (liabilities x)) = d}

/-- Allocate a clinical category prior according to random population sampling within that
category. Positive category masses are required for the probability interpretation. -/
noncomputable def configurationPrior {n : ℕ} {D : Type*} (t : Fin n → ℝ)
    (classify : (Fin n → Bool) → D) (clinical : D → ℝ≥0∞)
    (G : Measure (EuclideanSpace ℝ (Fin n ⊕ Fin n))) (c : Fin n → Bool) : ℝ≥0∞ :=
  clinical (classify c) * G (jointRegion t c) / G (diagnosticRegion t classify (classify c))

/-- Integrate the analytical joint density over a configuration and normalize by its
population mass. This is the score likelihood under the truncated Gaussian model. -/
noncomputable def configurationLikelihood {n : ℕ} (t : Fin n → ℝ)
    (m : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (V : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (c : Fin n → Bool) (s : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  (∫⁻ l in liabilityRegion t c,
      ENNReal.ofReal (MetaMathlibExt.multivariateGaussianPDFReal m V (jointVector l s))) /
    (multivariateGaussian m V) (jointRegion t c)

/-- Marginal score density for the clinical mixture of configurations. -/
noncomputable def evidence {n : ℕ} (p : (Fin n → Bool) → ℝ≥0∞)
    (q : (Fin n → Bool) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (s : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  ∑ c, q c s * p c

/-- Bayes weights, interpreted as probabilities only at positive finite evidence. -/
noncomputable def configurationPosterior {n : ℕ} (p : (Fin n → Bool) → ℝ≥0∞)
    (q : (Fin n → Bool) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (s : EuclideanSpace ℝ (Fin n)) (c : Fin n → Bool) : ℝ≥0∞ :=
  q c s * p c / evidence p q s

/-- Sum configuration probabilities over the fixed diagnostic classification table. -/
noncomputable def diagnosticPosterior {n : ℕ} {D : Type*} [DecidableEq D]
    (classify : (Fin n → Bool) → D) (post : (Fin n → Bool) → ℝ≥0∞) (d : D) : ℝ≥0∞ :=
  ∑ c, if classify c = d then post c else 0

/-- Transform each case-control score using its prevalence, training case fraction, and the
supplied analytical liability-scale transformation. -/
def liabilityScores {n : ℕ} (transform : Fin n → ℝ → ℝ → ℝ → ℝ)
    (K P raw : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun k => transform k (K k) (P k) (raw k))

/-- Full empirical score covariance in the reference panel, using divisor `r`. It includes
training-induced covariance; it is not adjusted by subtracting shared-control inflation. -/
noncomputable def referenceCovariance {n r : ℕ}
    (ref : Fin r → EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  fun k l => sxy (fun i => ref i k) (fun i => ref i l) / r

private noncomputable def split {n : ℕ} :
    EuclideanSpace ℝ (Fin n ⊕ Fin n) ≃ᵐ
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  (PiLp.sumPiLpEquivProdLpPiLp (𝕜 := ℝ) 2 (fun _ : Fin n ⊕ Fin n => ℝ)).toMeasurableEquiv.trans
    (MeasurableEquiv.toLp 2 _).symm
private lemma split_symm_apply {n : ℕ} (l s : EuclideanSpace ℝ (Fin n)) :
    split.symm (l, s) = jointVector l s := rfl
private lemma split_preserving {n : ℕ} :
    MeasurePreserving (split (n := n)) volume (volume.prod volume) :=
  (LinearIsometryEquiv.measurePreserving _).trans
    (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod _ _)
private lemma measurable_liabilities {n : ℕ} : Measurable (liabilities (n := n)) := by
  change Measurable (fun x => (split x).1)
  exact measurable_fst.comp split.measurable
private lemma measurable_scores {n : ℕ} : Measurable (scores (n := n)) := by
  change Measurable (fun x => (split x).2)
  exact measurable_snd.comp split.measurable
private lemma measurable_configuration {n : ℕ} (t : Fin n → ℝ) :
    Measurable (configuration t) := by
  apply Measurable.of_eval
  intro k
  have h : Measurable (fun l : EuclideanSpace ℝ (Fin n) =>
      if t k ≤ l k then true else false) :=
    Measurable.ite (measurableSet_le measurable_const (by fun_prop))
      measurable_const measurable_const
  convert h using 1
  ext l
  simp [configuration]
private lemma measurable_liabilityRegion {n : ℕ} (t : Fin n → ℝ) (c : Fin n → Bool) :
    MeasurableSet (liabilityRegion t c) :=
  (measurable_configuration t) (measurableSet_singleton c)
private lemma measurable_jointRegion {n : ℕ} (t : Fin n → ℝ) (c : Fin n → Bool) :
    MeasurableSet (jointRegion t c) :=
  measurable_liabilities (measurable_liabilityRegion t c)
private lemma category_mass {n : ℕ} {D : Type*} [DecidableEq D]
    (t : Fin n → ℝ) (classify : (Fin n → Bool) → D)
    (G : Measure (EuclideanSpace ℝ (Fin n ⊕ Fin n))) (d : D) :
    G (diagnosticRegion t classify d) =
      ∑ c, if classify c = d then G (jointRegion t c) else 0 := by
  classical
  have hset : diagnosticRegion t classify d =
      ⋃ c ∈ Finset.univ.filter (fun c => classify c = d), jointRegion t c := by
    ext x
    simp only [diagnosticRegion, jointRegion, liabilityRegion, Set.mem_ofPred_eq,
      Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      exact ⟨configuration t (liabilities x), h, rfl⟩
    · rintro ⟨c, h, hc⟩
      simpa [hc] using h
  rw [hset, measure_biUnion_finset]
  · exact Finset.sum_filter _ _
  · intro c _ c' _ hcc
    change Disjoint (jointRegion t c) (jointRegion t c')
    rw [Set.disjoint_left]
    intro x hx hx'
    exact hcc (hx.symm.trans hx')
  · intro c _
    exact measurable_jointRegion t c
private lemma sum_diagnostics {n : ℕ} {D : Type*} [Fintype D] [DecidableEq D]
    (classify : (Fin n → Bool) → D) (post : (Fin n → Bool) → ℝ≥0∞) :
    ∑ d, diagnosticPosterior classify post d = ∑ c, post c := by
  classical
  simp only [diagnosticPosterior]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  simp
private lemma normalize {n : ℕ} {D : Type*} [Fintype D] [DecidableEq D]
    (classify : (Fin n → Bool) → D) (p : (Fin n → Bool) → ℝ≥0∞)
    (q : (Fin n → Bool) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (s : EuclideanSpace ℝ (Fin n)) (h0 : 0 < evidence p q s) (ht : evidence p q s < ⊤) :
    (∀ c, configurationPosterior p q s c ≤ 1) ∧
    (∑ c, configurationPosterior p q s c = 1) ∧
    (∀ d, diagnosticPosterior classify (configurationPosterior p q s) d ≤ 1) ∧
    (∑ d, diagnosticPosterior classify (configurationPosterior p q s) d = 1) := by
  have hsum : ∑ c, configurationPosterior p q s c = 1 := by
    simp only [configurationPosterior, ← ENNReal.sum_div]
    exact (ENNReal.div_eq_one_iff h0.ne' ht.ne).mpr rfl
  refine ⟨?_, hsum, ?_, (sum_diagnostics _ _).trans hsum⟩
  · intro c
    rw [← hsum]
    exact Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ c)
  · intro d
    rw [diagnosticPosterior, ← hsum]
    apply Finset.sum_le_sum
    intro c _
    split_ifs <;> simp
private lemma measurable_truncated {n : ℕ} (t : Fin n → ℝ) (c : Fin n → Bool)
    (f : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ≥0∞) (hf : Measurable f) :
    Measurable (fun s => ∫⁻ l in liabilityRegion t c, f (jointVector l s)) := by
  have h : Measurable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      f (jointVector z.2 z.1)) :=
    hf.comp (split.symm.measurable.comp measurable_swap)
  exact h.lintegral_prod_right
private lemma truncated_density {n : ℕ} (t : Fin n → ℝ) (c : Fin n → Bool)
    (G : Measure (EuclideanSpace ℝ (Fin n ⊕ Fin n)))
    (f : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ≥0∞) (hf : Measurable f)
    (hG : G = volume.withDensity f) :
    (cond G (jointRegion t c)).map scores = volume.withDensity
      (fun s => (∫⁻ l in liabilityRegion t c, f (jointVector l s)) / G (jointRegion t c)) := by
  ext s hs
  rw [Measure.map_apply measurable_scores hs,
    cond_apply (measurable_jointRegion t c),
    withDensity_apply _ hs]
  have hpre : split.symm ⁻¹' (jointRegion t c ∩ scores ⁻¹' s) = liabilityRegion t c ×ˢ s := by
    ext z
    rcases z with ⟨l, y⟩
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod]
    rw [split_symm_apply]
    simp [jointRegion, liabilities, scores, jointVector]
  have hi : G (jointRegion t c ∩ scores ⁻¹' s) =
      ∫⁻ y in s, ∫⁻ l in liabilityRegion t c, f (jointVector l y) := by
    rw [hG, withDensity_apply _ ((measurable_jointRegion t c).inter (measurable_scores hs))]
    rw [← split_preserving.symm.setLIntegral_comp_preimage_emb
      split.symm.measurableEmbedding f (jointRegion t c ∩ scores ⁻¹' s), hpre]
    exact setLIntegral_prod_symm _ (hf.comp split.symm.measurable).aemeasurable
  rw [hi]
  simp only [div_eq_mul_inv]
  rw [lintegral_mul_const _ (measurable_truncated t c f hf), mul_comm]
private lemma measurable_likelihood {n : ℕ} (t : Fin n → ℝ)
    (m : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (V : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (c : Fin n → Bool) :
    Measurable (configurationLikelihood t m V c) := by
  have hf : Measurable (fun x =>
      ENNReal.ofReal (MetaMathlibExt.multivariateGaussianPDFReal m V x)) := by
    unfold MetaMathlibExt.multivariateGaussianPDFReal dotProduct mulVec
    fun_prop
  exact (measurable_truncated t c _ hf).div_const _
private lemma likelihood_density {n : ℕ} (t : Fin n → ℝ)
    (m : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (V : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (hV : V.PosDef) (c : Fin n → Bool) :
    (cond (multivariateGaussian m V) (jointRegion t c)).map scores =
      volume.withDensity (configurationLikelihood t m V c) := by
  have hf : Measurable (fun x =>
      ENNReal.ofReal (MetaMathlibExt.multivariateGaussianPDFReal m V x)) := by
    unfold MetaMathlibExt.multivariateGaussianPDFReal dotProduct mulVec
    fun_prop
  unfold configurationLikelihood
  exact truncated_density t c (multivariateGaussian m V)
    (fun x => ENNReal.ofReal (MetaMathlibExt.multivariateGaussianPDFReal m V x)) hf
    (MetaMathlibExt.multivariateGaussian_eq_withDensity m hV)
private lemma prior_category {n : ℕ} {D : Type*} [DecidableEq D]
    (t : Fin n → ℝ) (classify : (Fin n → Bool) → D) (clinical : D → ℝ≥0∞)
    (G : Measure (EuclideanSpace ℝ (Fin n ⊕ Fin n))) [IsFiniteMeasure G]
    (hcategories : ∀ d, 0 < G (diagnosticRegion t classify d)) (d : D) :
    ∑ c, (if classify c = d then configurationPrior t classify clinical G c else 0) =
      clinical d := by
  classical
  calc
    _ = (clinical d / G (diagnosticRegion t classify d)) *
        ∑ c, if classify c = d then G (jointRegion t c) else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      by_cases hc : classify c = d
      · simp [configurationPrior, hc, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
      · simp [hc]
    _ = clinical d / G (diagnosticRegion t classify d) *
        G (diagnosticRegion t classify d) := by
      rw [← category_mass]
    _ = clinical d := ENNReal.div_mul_cancel (hcategories d).ne' (measure_ne_top _ _)
private lemma prior_normalized {n : ℕ} {D : Type*} [Fintype D]
    (t : Fin n → ℝ) (classify : (Fin n → Bool) → D) (clinical : D → ℝ≥0∞)
    (hclinical : ∑ d, clinical d = 1)
    (G : Measure (EuclideanSpace ℝ (Fin n ⊕ Fin n))) [IsFiniteMeasure G]
    (hcategories : ∀ d, 0 < G (diagnosticRegion t classify d)) :
    ∑ c, configurationPrior t classify clinical G c = 1 := by
  classical
  rw [← sum_diagnostics classify]
  simpa only [diagnosticPosterior, prior_category t classify clinical G hcategories]
    using hclinical
private lemma atomic_density {n : ℕ} (p : (Fin n → Bool) → ℝ≥0∞) (hp : ∑ c, p c = 1) :
    (∑ c, (p c).toNNReal • Measure.dirac c) = Measure.count.withDensity p := by
  rw [count_withDensity, Measure.sum_fintype]
  apply Finset.sum_congr rfl
  intro c _
  have hpc : p c ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    (hp ▸ Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ c))
  change (↑(p c).toNNReal : ℝ≥0∞) • Measure.dirac c = p c • Measure.dirac c
  rw [ENNReal.coe_toNNReal hpc]
private lemma mixture_density {n : ℕ}
    (p : (Fin n → Bool) → ℝ≥0∞)
    (q : (Fin n → Bool) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (prior : Measure (Fin n → Bool)) (hprior : prior = Measure.count.withDensity p)
    (κ : Kernel (Fin n → Bool) (EuclideanSpace ℝ (Fin n)))
    (hκ : ∀ c, κ c = volume.withDensity (q c)) (hq : ∀ c, Measurable (q c)) :
    κ ∘ₘ prior = volume.withDensity (evidence p q) := by
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), hprior,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_of_finite p) (κ.measurable_coe hs),
    lintegral_count, tsum_fintype, withDensity_apply _ hs]
  change (∑ c, p c * κ c s) = ∫⁻ y in s, ∑ c, q c y * p c
  rw [lintegral_finsetSum _ (fun c _ => (hq c).mul_const _)]
  apply Finset.sum_congr rfl
  intro c _
  rw [hκ, withDensity_apply _ hs, lintegral_mul_const _ (hq c), mul_comm]
private lemma posterior_formulas {n : ℕ} {D : Type*} [DecidableEq D]
    (classify : (Fin n → Bool) → D)
    (p : (Fin n → Bool) → ℝ≥0∞)
    (q : (Fin n → Bool) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (prior : Measure (Fin n → Bool)) [IsFiniteMeasure prior]
    (hprior : prior = Measure.count.withDensity p)
    (κ : Kernel (Fin n → Bool) (EuclideanSpace ℝ (Fin n))) [IsMarkovKernel κ]
    (hκ : ∀ c, κ c = volume.withDensity (q c)) (hq : ∀ c, Measurable (q c))
    (hevidence : κ ∘ₘ prior = volume.withDensity (evidence p q)) :
    (∀ᵐ s ∂(κ ∘ₘ prior), 0 < evidence p q s ∧ evidence p q s < ⊤ ∧
      ∀ c, (κ†prior) s {c} = configurationPosterior p q s c) ∧
    (∀ᵐ s ∂(κ ∘ₘ prior), ∀ d, (κ†prior) s {c | classify c = d} =
      diagnosticPosterior classify (configurationPosterior p q s) d) := by
  have hE : Measurable (evidence p q) := by
    unfold evidence
    exact Finset.measurable_sum _ (fun c _ => (hq c).mul_const _)
  have hac : κ ∘ₘ prior ≪ volume := hevidence ▸ withDensity_absolutelyContinuous _ _
  have hfinite : ∫⁻ s, evidence p q s ≠ ⊤ := by
    have hu : ∫⁻ s, evidence p q s = (κ ∘ₘ prior) Set.univ := by
      rw [hevidence, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [hu]
    exact measure_ne_top _ _
  have hdomain : ∀ᵐ s ∂(κ ∘ₘ prior), 0 < evidence p q s ∧ evidence p q s < ⊤ := by
    rw [hevidence, ae_withDensity_iff hE]
    filter_upwards [ae_lt_top hE hfinite] with s hs h0
    exact ⟨pos_iff_ne_zero.mpr h0, hs⟩
  have hr c : ∀ᵐ s ∂(κ ∘ₘ prior), (κ c).rnDeriv (κ ∘ₘ prior) s = q c s / evidence p q s := by
    have hqc : ∀ᵐ s ∂(κ ∘ₘ prior), (κ c).rnDeriv volume s = q c s := by
      apply hac
      rw [hκ]
      exact Measure.rnDeriv_withDensity _ (hq c)
    have hEc : ∀ᵐ s ∂(κ ∘ₘ prior), (κ ∘ₘ prior).rnDeriv volume s = evidence p q s := by
      apply hac
      rw [hevidence]
      exact Measure.rnDeriv_withDensity _ hE
    filter_upwards [Measure.rnDeriv_eq_div
      (hκ c ▸ withDensity_absolutelyContinuous _ _) hac, hqc, hEc] with s hs hqs hEs
    exact hs.trans (by rw [hqs, hEs])
  have hpost : ∀ᵐ s ∂(κ ∘ₘ prior), (κ†prior) s =
      Measure.count.withDensity (fun c => configurationPosterior p q s c) := by
    filter_upwards [posterior_eq_withDensity_of_countable κ prior, ae_all_iff.mpr hr] with s hs hrs
    rw [hs]
    nth_rw 1 [hprior]
    rw [← withDensity_mul]
    · congr 1
      ext c
      simp only [Pi.mul_apply]
      rw [hrs c]
      simp [configurationPosterior, div_eq_mul_inv, mul_comm, mul_assoc]
    · exact measurable_of_finite _
    · exact measurable_of_finite _
  constructor
  · filter_upwards [hdomain, hpost] with s hs hps
    refine ⟨hs.1, hs.2, ?_⟩
    intro c
    rw [hps, withDensity_apply _ (measurableSet_singleton c), lintegral_singleton]
    simp
  · filter_upwards [hpost] with s hs d
    rw [hs, withDensity_apply _ (Set.toFinite _).measurableSet,
      ← lintegral_indicator (Set.toFinite _).measurableSet, lintegral_count, tsum_fintype]
    apply Finset.sum_congr rfl
    intro c _
    simp [Set.indicator_apply]

private lemma marginal_prevalence {n : ℕ} (t : Fin n → ℝ)
    (m : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (V : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (hV : V.PosDef)
    (hstandard : ∀ k, m (Sum.inl k) = 0 ∧ V (Sum.inl k) (Sum.inl k) = 1) (k : Fin n) :
    (multivariateGaussian m V).real {x | t k ≤ x (Sum.inl k)} = prevalence (t k) := by
  have h := (measurePreserving_eval_multivariateGaussian (μ := m) (S := V)
    (i := Sum.inl k) hV.posSemidef).hasLaw
  rw [(hstandard k).1, (hstandard k).2, Real.toNNReal_one] at h
  exact measureReal_case h (t k)
/-- **DDx-PRS configuration and diagnostic posteriors.** The `2^n` liability-threshold regions
partition the population. Random sampling within each diagnostic category allocates its clinical
prior to these regions. A joint Gaussian model supplies their truncated score likelihoods;
Bayes weights give the configuration posterior and their diagnostic sums are probabilities.

The case-control score transformation and the analytical liability and liability-score covariance
prescriptions are supplied model inputs. Their arguments are prevalences, case fractions,
liability-scale SNP heritabilities, genetic correlations, and reference-panel score covariances.
The population identity `corrSq_liability_eq` does not derive the case-control transformation.
The cross-trait models identify genetic cross-moments, with potentially overlapping training
samples; they are not assumed to establish standardized association scores. The full empirical
reference covariance includes shared-control inflation.

Positive definite joint covariance, positive truncation/category masses, and positive finite
evidence ensure all normalizations are valid. The posterior kernel is identified almost
everywhere under the evidence law, as in
`Cslib.MachineLearning.Bayesian.posterior_ae_eq_of_mul_eq`; the displayed Bayes weights are
pointwise on the stated evidence domain. Normalization is a conclusion, not a hypothesis.
All densities below are explicit Gaussian integrals of these inputs. No labeled tuning sample
is an argument of the construction.

Source: W. J. Peyrot, G. Panagiotaropoulou, L. M. Olde Loohuis et al., "Distinguishing different
psychiatric disorders using DDx-PRS", Nature Genetics (2026),
https://doi.org/10.1038/s41588-026-02684-x, Results, "Overview of methods", Equation (1),
and Methods, "DDx-PRS method", steps 1–4 and Equation (2). -/
public theorem ddx_prs_posterior {n r M pool : ℕ} (hn : 0 < n) (hr : 0 < r)
    {D Ω : Type*} [Fintype D] [DecidableEq D] [MeasurableSpace Ω]
    (training : Measure Ω) (cross : Fin n → Fin n → CrossTraitModel training pool M)
    (t P : Fin n → ℝ) (hP : ∀ k, 0 < P k ∧ P k < 1)
    (N : Fin n → ℕ) (ld χ : Fin n → Fin M → ℝ)
    (rG : Matrix (Fin n) (Fin n) ℝ)
    (transform : Fin n → ℝ → ℝ → ℝ → ℝ)
    (refRaw : Fin r → Fin n → ℝ) (raw : Fin n → ℝ)
    (liabilityCov : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ →
      Matrix (Fin n) (Fin n) ℝ)
    (liabilityScoreCov : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ →
      Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (m : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (V : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (hV : V.PosDef)
    (classify : (Fin n → Bool) → D) (clinical : D → ℝ≥0∞)
    (hclinical : ∑ d, clinical d = 1)
    (κ : Kernel (Fin n → Bool) (EuclideanSpace ℝ (Fin n))) [IsMarkovKernel κ]
    (hκ : ∀ c, κ c = (cond (multivariateGaussian m V) (jointRegion t c)).map scores)
    (hstandard : ∀ k, m (Sum.inl k) = 0 ∧ V (Sum.inl k) (Sum.inl k) = 1)
    (hcross : ∀ k l, (cross k l).rhoG = rG k l *
      Real.sqrt (liabilityH2Hat (t k) (P k) (N k) M (ld k) (χ k)) *
      Real.sqrt (liabilityH2Hat (t l) (P l) (N l) M (ld l) (χ l)))
    (hblocks :
      let h2 := fun k => liabilityH2Hat (t k) (P k) (N k) M (ld k) (χ k);
      let R := referenceCovariance
        (fun i => liabilityScores transform (fun k => prevalence (t k)) P (refRaw i));
      (∀ k l, V (Sum.inl k) (Sum.inl l) = liabilityCov h2 rG k l) ∧
      (∀ k l, V (Sum.inr k) (Sum.inr l) = R k l) ∧
      (∀ k, m (Sum.inr k) = sampleMean (fun i =>
        liabilityScores transform (fun l => prevalence (t l)) P (refRaw i) k)) ∧
      (∀ k l, V (Sum.inl k) (Sum.inr l) = liabilityScoreCov h2 rG R k l))
    (hregions : ∀ c, 0 < (multivariateGaussian m V) (jointRegion t c))
    (hcategories : ∀ d, 0 < (multivariateGaussian m V) (diagnosticRegion t classify d)) :
    let G := multivariateGaussian m V;
    let p := configurationPrior t classify clinical G;
    let q := configurationLikelihood t m V;
    let prior := ∑ c, (p c).toNNReal • Measure.dirac c;
    (Fintype.card (Fin n → Bool) = 2 ^ n) ∧
    (∀ l, ∃! c, l ∈ liabilityRegion t c) ∧
    (∀ l k, caseInd (fun y : EuclideanSpace ℝ (Fin n) => y k) (t k) l =
      if configuration t l k then 1 else 0) ∧
    (∀ k, G.real {x | t k ≤ x (Sum.inl k)} = prevalence (t k)) ∧
    (∀ d, ∑ c, (if classify c = d then p c else 0) = clinical d) ∧
    (∑ c, p c = 1) ∧
    (prior = Measure.count.withDensity p) ∧
    (G = volume.withDensity fun x =>
      ENNReal.ofReal (MetaMathlibExt.multivariateGaussianPDFReal m V x)) ∧
    (∀ c, κ c = volume.withDensity (q c)) ∧
    (κ ∘ₘ prior = volume.withDensity (evidence p q)) ∧
    (∀ᵐ s ∂(κ ∘ₘ prior), 0 < evidence p q s ∧ evidence p q s < ⊤ ∧
      ∀ c, (κ†prior) s {c} = configurationPosterior p q s c) ∧
    (∀ s, 0 < evidence p q s → evidence p q s < ⊤ →
      (∀ c, configurationPosterior p q s c ≤ 1) ∧
      (∑ c, configurationPosterior p q s c = 1) ∧
      (∀ d, diagnosticPosterior classify (configurationPosterior p q s) d ≤ 1) ∧
      (∑ d, diagnosticPosterior classify (configurationPosterior p q s) d = 1)) ∧
    (∀ᵐ s ∂(κ ∘ₘ prior), ∀ d, (κ†prior) s {c | classify c = d} =
      diagnosticPosterior classify (configurationPosterior p q s) d) ∧
    (let s := liabilityScores transform (fun k => prevalence (t k)) P raw;
      0 < evidence p q s → evidence p q s < ⊤ →
        ∑ d, diagnosticPosterior classify (configurationPosterior p q s) d = 1)
    := by
  have _ := hn
  have _ := hr
  have _ := hP
  have _ := hcross
  have _ := hblocks
  have _ := hregions
  classical
  let G := multivariateGaussian m V
  let p := configurationPrior t classify clinical G
  let q := configurationLikelihood t m V
  let prior := ∑ c, (p c).toNNReal • Measure.dirac c
  have hp : ∑ c, p c = 1 := prior_normalized t classify clinical hclinical G hcategories
  have hprior : prior = Measure.count.withDensity p := atomic_density p hp
  have : IsProbabilityMeasure prior := ⟨by
    rw [hprior, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_count, tsum_fintype, hp]⟩
  have hG : G = volume.withDensity (fun x =>
      ENNReal.ofReal (MetaMathlibExt.multivariateGaussianPDFReal m V x)) :=
    MetaMathlibExt.multivariateGaussian_eq_withDensity m hV
  have hq : ∀ c, Measurable (q c) := measurable_likelihood t m V
  have hκq : ∀ c, κ c = volume.withDensity (q c) := by
    intro c
    rw [hκ c]
    exact likelihood_density t m V hV c
  have hE : κ ∘ₘ prior = volume.withDensity (evidence p q) :=
    mixture_density p q prior hprior κ hκq hq
  obtain ⟨hpost, hdiag⟩ := posterior_formulas classify p q prior hprior κ hκq hq hE
  refine ⟨?_, ?_⟩
  · simp
  refine ⟨?_, ?_⟩
  · intro l
    change ∃! c, configuration t l = c
    exact ⟨configuration t l, rfl, fun c hc => hc.symm⟩
  refine ⟨?_, ?_⟩
  · intro l k
    by_cases h : t k ≤ l k <;> simp [caseInd, configuration, h]
  refine ⟨?_, ?_⟩
  · exact marginal_prevalence t m V hV hstandard
  refine ⟨prior_category t classify clinical G hcategories, hp, hprior, hG, hκq, hE, hpost,
    normalize classify p q, hdiag, ?_⟩
  exact fun h0 ht => (normalize classify p q _ h0 ht).2.2.2

end WantedExt.Biology.DDxPRSPosteriorWanted
